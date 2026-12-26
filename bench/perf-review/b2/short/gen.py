#!/usr/bin/env python3
"""gen.py <folder>: the short-fold programs, one per fold and length (7, 17, 31, 45, 101 cells). Every step of a recurrence
makes a temporary with a map that depends on the step, then folds it, so the fold reads cells written just before.
`sumcN`: the map is a plain copy, whose fold a compiler may move out of the loop."""
import sys, os
out = sys.argv[1]; os.makedirs(out, exist_ok=True)
STEPS = {7: 6000001, 17: 4000037, 31: 3000017, 45: 2000003, 101: 1000003}
FOLDS = {'sum': 'reduce(w, (+))', 'norm2': 'sqrt(reduce(method_for(w) <@> lambda(v) -> v * v, (+)))', 'dot': 'prodsum(w, y)',
         'poly': 'reduce(method_for(w) <@> lambda(v) -> ((v * 0.3 + 0.7) * v - 0.2) * v + 1.1, (+))',
         'max': 'reduce(w, lambda(a, b) -> if a > b then a else b)',
         'two': '{ let (p, q) = reduce((method_for(w) <@> lambda(v) -> v) <&!> (method_for(w) <@> lambda(v) -> v * v), (+))\n'
                '                                   p + q }', 'sumc': 'reduce(w, (+))'}
for n, q in STEPS.items():
    for name, fold in FOLDS.items():
        cell = 'v' if name == 'sumc' else 'v * c(t) + 0.25'
        open(f'{out}/{name}{n}.blade', 'w').write(f'''type N = Idx<{n}>
type Q = Idx<{q}>
let x: Array<Float64 like N> = method_for(range<N>) <@> lambda(i) -> Float64((Int64(i) * 31) % 1009) * 0.001 |> compute
let y: Array<Float64 like N> = method_for(range<N>) <@> lambda(i) -> Float64((Int64(i) * 17) % 1013) * 0.001 |> compute
let c = method_for(range<Q>) <@> lambda(q) -> 1.0 + Float64(Int64(q)) * 0.0001 |> compute
let rec s: Array<Float64 like Q> =
    match s with
    | zero -> zero
    | prefix :: t -> prefix :: {{ let w = method_for(x) <@> lambda(v) -> {cell} |> compute
                                 prefix(t - 1) * 0.5 + c(t) * {fold} }}
let checksum = s(({q - 1} : Q))
''')
