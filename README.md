# Tong, Prakash, Tsourakakis, Eliassi-Rad, Faloutsos, Chau 2010, in Lean

A Lean 4 formalization, in progress, of Tong, Prakash, Tsourakakis, Eliassi-Rad, Faloutsos, Chau (2010), "On the Vulnerability of Large Graphs", <https://doi.org/10.1109/icdm.2010.54>.

This paper belongs to the hub [lean4-netsci-connectivity](https://github.com/formal-network-science/lean4-netsci-connectivity) (Connectivity optimization), in the collection rooted at
[lean4-netsci](https://github.com/formal-network-science/lean4-netsci).

This page is rewritten when the formalization is done.

## Building

```sh
lake exe cache get
lake build
```

Lean and Mathlib `v4.37.0-rc1` ([`lean-toolchain`](lean-toolchain),
[`lake-manifest.json`](lake-manifest.json)).

## License

Apache-2.0: [LICENSE](LICENSE).
