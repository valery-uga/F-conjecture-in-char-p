# Optional reconstruction of the characteristic-two certificates

The checked-in Lean source is sufficient for the kernel verification.
The Python files reconstruct it from the sibling `p2` data.
Run the following from `lean` to compare outputs in a fresh directory.

```sh
here="$PWD"
out=$(mktemp -d)
(
    cd "$out" || exit 1
    python3 "$here/two-certificates/gen.py" &&
    python3 "$here/two-certificates/checks.py" &&
    for f in Two*.lean ; do cmp "$f" "$here/$f" || exit 1 ; done
)
```

The first program constructs the two permutations of the finite labels,
the packed subset columns and the switch networks. The second uses
`pair.py` to select witnesses for upper bounds on the four flag values.
The geometric criteria use only the certified bounds. The kernel checks
the data, bounds and inequalities on all columns.
