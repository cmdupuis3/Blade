# Trees

Status: built for shapes fixed at compile time. A `TreeIdx` axis has one cell per leaf of a tree. The
design for graphs, and for the parts of trees not built, is [graphs-trees.md](graphs-trees.md). Tests:
`blade test trees`, `blade test treerank`.

## Declaring and reading

A shape is the number of children of each node, listed depth first:

```blade
let static crystal = [2, 2, 0, 0, 3, 0, 0, 0]   // a root with two children, of 2 and 3 leaves
type CrystalIdx = TreeIdx<crystal>
let T: Array<Float64 like CrystalIdx> = [1.0, 2.0, 3.0, 4.0, 5.0]   // one value per leaf

let cell = T((1, 2))          // the path from the root to a leaf
let same = T((1))((2))        // the same path in two steps
let total = reduce(T, (+))
// EXPECT: cell = 5.0
// EXPECT: same = 5.0
// EXPECT: total = 15.0
```

A path is one argument, a tuple of child numbers, and each number is a literal. The position is worked
out while compiling, so a read costs one load. A path that leaves the tree or stops above a leaf is
refused (BL4003). A list that is not a tree is BL4021.

## Working on every leaf

`leaves(T)` is the same storage seen as an ordinary axis. It copies nothing, and everything that works on
arrays works on it:

```blade
let static crystal = [2, 2, 0, 0, 3, 0, 0, 0]
type CrystalIdx = TreeIdx<crystal>
let T: Array<Float64 like CrystalIdx> = [1.0, 2.0, 3.0, 4.0, 5.0]
let scaled = method_for(leaves(T)) <@> lambda(x) -> x * 10.0 |> compute
let by_node: Array<Float64 like NodeIdx<crystal>> = Float64(0..8)   // one cell per node, inner nodes too
// EXPECT: scaled = [10.0, 20.0, 30.0, 40.0, 50.0]
```

`LeafIdx<crystal>` is `Idx<5>` and `NodeIdx<crystal>` is `Idx<8>`: plain axes, with nothing about the
tree left in them.

## Trees and functions

A parameter may be a tree. The argument must then be the same tree: two shapes with equal numbers of
leaves are different types, and so are two names for one shape. A tree cannot be passed as a plain array
or a `T^1`, which would lose its shape without saying so. Pass `leaves(T)`.

## Refused

`method_for(T)` (use `leaves(T)`); a path with a variable or `_` in it; a subtree bound to a name; reading
an array that has a tree axis beside other axes, although it can be built and printed.

## Not built

- Nested shapes (`[[leaf, leaf], [leaf]]`) and `degrees(...)`.
- Paths chosen at run time. A tree's nodes can have different numbers of children, so such a read needs
  a run-time check and a rule for stopping at an inner node.
- Subtrees as values.
- Shapes read at run time, and symmetry between siblings.
- Walks over a graph, in the form the design writes them: a recursive array cannot hold positions
  (`Nat<Node>`, BL3030). Keep them as `Int64`.
