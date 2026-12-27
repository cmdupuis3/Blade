// figure.hpp -- the plotly-figure subset gr-render understands, and the
// reader that turns parsed JSON into it.
//
// The accepted shape is exactly what Blade's stdlib/plot.blade emits:
//
//   {"data":[ trace... ], "layout":{...}}
//
//   trace = {"type":"contour","x":[..],"y":[..],"z":[[..],..],
//            "colorscale":"Viridis","contours":{"coloring":"fill"|"lines"},
//            "ncontours":N}
//         | {"type":"heatmap","x":[..],"y":[..],"z":[[..],..],"colorscale":".."}
//         | {"type":"scatter","mode":"lines"|"markers","x":[..],"y":[..]}
//
//   layout = {"title":{"text":".."},"xaxis":{"title":{"text":".."}},
//             "yaxis":{"title":{"text":".."}},"autosize":true}
//
// z is row-major: z[i][j] is the value at y[i], x[j].  Missing x/y default to
// integer indices.  null / NaN / Infinity all read as non-finite doubles.
#pragma once

#include <algorithm>
#include <cmath>
#include <cstdlib>
#include <string>
#include <utility>
#include <vector>

#include "json.hpp"

namespace grr {

enum class Kind { ContourFill, ContourLines, Heatmap, Scatter };

// One stop of an inline colorscale: a position in [0,1] and a colour.
struct Stop {
  double pos, r, g, b;  // channels in [0,1]
};

struct Trace {
  Kind kind = Kind::Scatter;
  std::vector<double> x, y;  // grid axes, or scatter point coordinates
  std::vector<double> z;     // row-major ny*nx (grid traces only)
  int nx = 0, ny = 0;
  std::string colorscale = "Viridis";
  // An INLINE colorscale: plotly's `[[pos, "colour"], ...]` form, which is how
  // stdlib/plot.blade spells a scale that has no plotly name (its Depth map).
  // Non-empty means it wins over `colorscale`; it then runs from position 0
  // to position 1 with strictly increasing positions in between.
  std::vector<Stop> stops;
  // The series name (scatter traces): its legend entry.
  std::string name;
  int ncontours = 10;
  bool lines = false, markers = false;
  // Fixed color range (plotly zmin/zmax on a grid trace). When set, colors,
  // contour levels and the colorbar follow [zmin, zmax] instead of the data
  // range -- what keeps one color scale across the frames of an animation.
  bool zfixed = false;
  double zmin = 0.0, zmax = 0.0;

  bool isGrid() const { return kind != Kind::Scatter; }
};

struct Figure {
  std::vector<Trace> traces;
  std::string title, xlabel, ylabel;
  // layout.showlegend: 1 / 0 as given, -1 when absent. Absent follows plotly:
  // a legend appears once there are two series to tell apart.
  int showlegend = -1;
};

namespace detail {

inline std::vector<double> numArray(const bj::Value &v, const char *what) {
  if (!v.is(bj::Type::Array)) throw bj::Error(std::string(what) + ": expected an array");
  std::vector<double> out;
  out.reserve(v.items.size());
  for (const bj::Value &e : v.items) out.push_back(bj::asNumber(e, what));
  return out;
}

// One CSS colour as plotly writes them in a colorscale: `#rgb`, `#rrggbb`,
// `rgb(r, g, b)` or `rgba(r, g, b, a)` (the alpha is dropped: a colormap entry
// is opaque). False for anything else, named colours included.
inline bool parseColor(const std::string &text, double &r, double &g, double &b) {
  std::string s;
  for (char c : text)
    if (c != ' ' && c != '\t') s += char(c >= 'A' && c <= 'Z' ? c - 'A' + 'a' : c);
  auto hex = [](char c) -> int {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    return -1;
  };
  if (!s.empty() && s[0] == '#') {
    if (s.size() == 4) {
      int v[3];
      for (int i = 0; i < 3; ++i)
        if ((v[i] = hex(s[std::size_t(i) + 1])) < 0) return false;
      r = v[0] * 17 / 255.0;
      g = v[1] * 17 / 255.0;
      b = v[2] * 17 / 255.0;
      return true;
    }
    if (s.size() == 7) {
      int v[6];
      for (int i = 0; i < 6; ++i)
        if ((v[i] = hex(s[std::size_t(i) + 1])) < 0) return false;
      r = (v[0] * 16 + v[1]) / 255.0;
      g = (v[2] * 16 + v[3]) / 255.0;
      b = (v[4] * 16 + v[5]) / 255.0;
      return true;
    }
    return false;
  }
  const bool rgba = s.compare(0, 5, "rgba(") == 0;
  if (!rgba && s.compare(0, 4, "rgb(") != 0) return false;
  if (s.back() != ')') return false;
  const std::string body = s.substr(rgba ? 5 : 4, s.size() - (rgba ? 6 : 5));
  double ch[4] = {0, 0, 0, 1};
  int n = 0;
  std::size_t at = 0;
  while (at <= body.size() && n < 4) {
    std::size_t comma = body.find(',', at);
    if (comma == std::string::npos) comma = body.size();
    const std::string part = body.substr(at, comma - at);
    if (part.empty()) return false;
    char *end = nullptr;
    ch[n] = std::strtod(part.c_str(), &end);
    if (end == part.c_str() || *end != '\0' || !std::isfinite(ch[n])) return false;
    ++n;
    at = comma + 1;
  }
  if (at <= body.size() || n != (rgba ? 4 : 3)) return false;
  auto unit = [](double v) { return v < 0 ? 0.0 : v > 255 ? 1.0 : v / 255.0; };
  r = unit(ch[0]);
  g = unit(ch[1]);
  b = unit(ch[2]);
  return true;
}

// plotly's inline colorscale, `[[pos, "colour"], ...]`, as stops that run from
// 0 to 1 with strictly increasing positions -- or nothing at all. A scale that
// cannot be read whole (a stop that is not a pair, a colour this reader does
// not know, positions out of order or out of range) is dropped, and the trace
// keeps its named scale: a colormap is presentation, not data, so a bad one is
// never an error. Two stops at the same position are plotly's spelling of a
// hard edge; the second is moved up by less than one colormap entry.
inline std::vector<Stop> readStops(const bj::Value &cs) {
  std::vector<Stop> out;
  if (!cs.is(bj::Type::Array) || cs.items.size() < 2) return out;
  for (const bj::Value &item : cs.items) {
    if (!item.is(bj::Type::Array) || item.items.size() != 2) return {};
    const bj::Value &pos = item.items[0];
    const bj::Value &col = item.items[1];
    if (!pos.is(bj::Type::Number) || !col.is(bj::Type::String)) return {};
    Stop s{pos.number, 0, 0, 0};
    if (!std::isfinite(s.pos) || s.pos < 0.0 || s.pos > 1.0) return {};
    if (!parseColor(col.text, s.r, s.g, s.b)) return {};
    if (!out.empty()) {
      if (s.pos < out.back().pos) return {};
      if (s.pos == out.back().pos) s.pos = out.back().pos + 1e-4;
      if (s.pos > 1.0) return {};
    }
    out.push_back(s);
  }
  if (out.front().pos > 0.0) out.insert(out.begin(), Stop{0.0, out.front().r, out.front().g, out.front().b});
  if (out.back().pos < 1.0) out.push_back(Stop{1.0, out.back().r, out.back().g, out.back().b});
  return out;
}

// "title" may be either a bare string or plotly's {"text": "..."} object.
inline std::string titleText(const bj::Value *owner) {
  if (!owner) return std::string();
  const bj::Value *t = owner->get("title");
  if (!t) return std::string();
  if (t->is(bj::Type::String)) return t->text;
  if (t->is(bj::Type::Object)) {
    const bj::Value *txt = t->get("text");
    if (txt && txt->is(bj::Type::String)) return txt->text;
  }
  return std::string();
}

inline void readGrid(const bj::Value &tr, Trace &t) {
  const bj::Value *zv = tr.get("z");
  if (!zv) throw bj::Error("trace: 'z' is required for contour/heatmap");
  if (!zv->is(bj::Type::Array) || zv->items.empty())
    throw bj::Error("trace.z: expected a non-empty array of rows");
  t.ny = int(zv->items.size());
  for (int i = 0; i < t.ny; ++i) {
    const bj::Value &row = zv->items[std::size_t(i)];
    if (!row.is(bj::Type::Array)) throw bj::Error("trace.z: every row must be an array");
    if (i == 0) {
      t.nx = int(row.items.size());
      if (t.nx == 0) throw bj::Error("trace.z: rows must be non-empty");
      t.z.reserve(std::size_t(t.nx) * std::size_t(t.ny));
    } else if (int(row.items.size()) != t.nx) {
      throw bj::Error("trace.z: rows have differing lengths (" +
                      std::to_string(row.items.size()) + " vs " + std::to_string(t.nx) + ")");
    }
    for (const bj::Value &e : row.items) t.z.push_back(bj::asNumber(e, "trace.z"));
  }

  const bj::Value *xv = tr.get("x");
  const bj::Value *yv = tr.get("y");
  if (xv && !xv->isNull()) {
    t.x = numArray(*xv, "trace.x");
    if (int(t.x.size()) != t.nx)
      throw bj::Error("trace.x has " + std::to_string(t.x.size()) + " entries but z rows are " +
                      std::to_string(t.nx) + " wide");
  } else {
    t.x.resize(std::size_t(t.nx));
    for (int j = 0; j < t.nx; ++j) t.x[std::size_t(j)] = j;
  }
  if (yv && !yv->isNull()) {
    t.y = numArray(*yv, "trace.y");
    if (int(t.y.size()) != t.ny)
      throw bj::Error("trace.y has " + std::to_string(t.y.size()) + " entries but z has " +
                      std::to_string(t.ny) + " rows");
  } else {
    t.y.resize(std::size_t(t.ny));
    for (int i = 0; i < t.ny; ++i) t.y[std::size_t(i)] = i;
  }

  for (double v : t.x)
    if (!std::isfinite(v)) throw bj::Error("trace.x: grid axes must be finite");
  for (double v : t.y)
    if (!std::isfinite(v)) throw bj::Error("trace.y: grid axes must be finite");

  // GR wants strictly ascending grid axes.  A strictly descending axis is
  // flipped in place (with its z data); anything else is an error.
  auto ascending = [](const std::vector<double> &v) {
    for (std::size_t i = 1; i < v.size(); ++i)
      if (v[i] <= v[i - 1]) return false;
    return true;
  };
  auto descending = [](const std::vector<double> &v) {
    for (std::size_t i = 1; i < v.size(); ++i)
      if (v[i] >= v[i - 1]) return false;
    return true;
  };
  if (t.nx > 1 && !ascending(t.x)) {
    if (!descending(t.x)) throw bj::Error("trace.x: grid axis must be monotonic");
    for (int i = 0; i < t.ny; ++i)
      for (int j = 0; j < t.nx / 2; ++j)
        std::swap(t.z[std::size_t(i) * t.nx + j], t.z[std::size_t(i) * t.nx + (t.nx - 1 - j)]);
    for (int j = 0; j < t.nx / 2; ++j) std::swap(t.x[std::size_t(j)], t.x[std::size_t(t.nx - 1 - j)]);
  }
  if (t.ny > 1 && !ascending(t.y)) {
    if (!descending(t.y)) throw bj::Error("trace.y: grid axis must be monotonic");
    for (int i = 0; i < t.ny / 2; ++i)
      for (int j = 0; j < t.nx; ++j)
        std::swap(t.z[std::size_t(i) * t.nx + j],
                  t.z[std::size_t(t.ny - 1 - i) * t.nx + j]);
    for (int i = 0; i < t.ny / 2; ++i) std::swap(t.y[std::size_t(i)], t.y[std::size_t(t.ny - 1 - i)]);
  }

  // Fixed color range: plotly semantics make a present zmin/zmax pair
  // authoritative (plot.blade also stamps "zauto":false, which needs no
  // reading -- the pair's presence is the signal). A degenerate or
  // non-finite pair falls back to the automatic range rather than erroring,
  // the same presentation-not-data rule unknown colorscales follow.
  const bj::Value *zlo = tr.get("zmin");
  const bj::Value *zhi = tr.get("zmax");
  if (zlo && zlo->is(bj::Type::Number) && zhi && zhi->is(bj::Type::Number) &&
      std::isfinite(zlo->number) && std::isfinite(zhi->number) && zhi->number > zlo->number) {
    t.zfixed = true;
    t.zmin = zlo->number;
    t.zmax = zhi->number;
  }
}

}  // namespace detail

inline Figure readFigure(const bj::Value &root) {
  if (!root.is(bj::Type::Object)) throw bj::Error("figure: expected a JSON object");
  const bj::Value *data = root.get("data");
  if (!data || !data->is(bj::Type::Array))
    throw bj::Error("figure.data: expected an array of traces");
  if (data->items.empty()) throw bj::Error("figure.data: no traces to render");

  Figure fig;
  for (const bj::Value &tr : data->items) {
    if (!tr.is(bj::Type::Object)) throw bj::Error("figure.data: every trace must be an object");
    const bj::Value *ty = tr.get("type");
    std::string type = ty && ty->is(bj::Type::String) ? ty->text : std::string("scatter");

    Trace t;
    const bj::Value *cs = tr.get("colorscale");
    if (cs && cs->is(bj::Type::String)) t.colorscale = cs->text;
    else if (cs) t.stops = detail::readStops(*cs);

    if (type == "contour") {
      std::string coloring = "fill";
      const bj::Value *c = tr.get("contours");
      if (c && c->is(bj::Type::Object)) {
        const bj::Value *col = c->get("coloring");
        if (col && col->is(bj::Type::String)) coloring = col->text;
      }
      t.kind = (coloring == "lines" || coloring == "none") ? Kind::ContourLines : Kind::ContourFill;
      const bj::Value *nc = tr.get("ncontours");
      if (nc && nc->is(bj::Type::Number)) {
        double n = nc->number;
        if (!(n >= 2)) n = 2;
        if (n > 256) n = 256;
        t.ncontours = int(n);
      }
      detail::readGrid(tr, t);
    } else if (type == "heatmap") {
      t.kind = Kind::Heatmap;
      detail::readGrid(tr, t);
    } else if (type == "scatter" || type == "scattergl") {
      t.kind = Kind::Scatter;
      std::string mode = "lines";
      const bj::Value *m = tr.get("mode");
      if (m && m->is(bj::Type::String)) mode = m->text;
      t.lines = mode.find("lines") != std::string::npos;
      t.markers = mode.find("markers") != std::string::npos;
      if (!t.lines && !t.markers) t.lines = true;  // "none" etc: draw something
      const bj::Value *nm = tr.get("name");
      if (nm && nm->is(bj::Type::String)) t.name = nm->text;
      const bj::Value *xv = tr.get("x");
      const bj::Value *yv = tr.get("y");
      if (!yv) throw bj::Error("scatter trace: 'y' is required");
      t.y = detail::numArray(*yv, "trace.y");
      if (xv && !xv->isNull()) {
        t.x = detail::numArray(*xv, "trace.x");
      } else {
        t.x.resize(t.y.size());
        for (std::size_t i = 0; i < t.y.size(); ++i) t.x[i] = double(i);
      }
      if (t.x.size() != t.y.size())
        throw bj::Error("scatter trace: x and y have different lengths (" +
                        std::to_string(t.x.size()) + " vs " + std::to_string(t.y.size()) + ")");
      if (t.x.empty()) throw bj::Error("scatter trace: x/y are empty");
    } else {
      throw bj::Error("figure.data: unsupported trace type '" + type + "'");
    }
    fig.traces.push_back(std::move(t));
  }

  const bj::Value *layout = root.get("layout");
  if (layout && layout->is(bj::Type::Object)) {
    fig.title = detail::titleText(layout);
    const bj::Value *xa = layout->get("xaxis");
    const bj::Value *ya = layout->get("yaxis");
    if (xa && xa->is(bj::Type::Object)) fig.xlabel = detail::titleText(xa);
    if (ya && ya->is(bj::Type::Object)) fig.ylabel = detail::titleText(ya);
    const bj::Value *sl = layout->get("showlegend");
    if (sl && sl->is(bj::Type::Bool)) fig.showlegend = sl->boolean ? 1 : 0;
  }
  return fig;
}

}  // namespace grr
