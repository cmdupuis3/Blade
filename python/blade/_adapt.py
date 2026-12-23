"""Arguments that are neither NumPy arrays nor numbers: labelled arrays, datasets.

Each kind of container has an adapter, `adapter(function, args) -> result`, which turns the call into one on plain
arrays (through `function.derive(...)`, with the types the labels give) and puts the labels back on the result.
A kind is resolved once; a kind no resolver knows is left to the boundary, which refuses it by name.
"""

_resolvers = []     # kind -> adapter or None; a resolver imports its package only when it sees one of its kinds
_known = {}


def resolver(find):
    _resolvers.append(find)
    return find


def adapter_for(kind):
    try:
        return _known[kind]
    except KeyError:
        found = None
        for find in _resolvers:
            found = find(kind)
            if found is not None:
                break
        _known[kind] = found
        return found


def spread(function, args, kwargs):
    """One argument that stands for several (a dataset): the arguments it stands for. Anything else: as given."""
    of = getattr(adapter_for(type(args[0])), "spread", None)
    return (args, kwargs) if of is None else of(function, args[0], kwargs)
