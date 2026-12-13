# [Two-Level Weight Connectivity, Linear Lowering Crossings in Relative Langlands Duality, and Orbit-Dimension Stability for Vogan Varieties](paper.pdf)

David Leen

December 2026 · Preprint · License: CC BY 4.0

## Result

The graph on any two consecutive nonempty principal-height levels of an irreducible representation is connected by simple root operators in characteristic zero. On the actual integral lattice of an untwisted BZSV §4.3 datum, the graph identifies the positive-to-negative crossings. The argument proves all three numbered assertions of Conjecture 4.3.16, including integral monoid membership and exact linear root-space surjectivity for proper dual subgroups with arbitrary interior weight multiplicities. It also proves symplecticity and equality of the maximal and full sets of dominant color translates.

The companion section proves Working Hypothesis 13.4(a2) of Cunningham–Hazeltine–Liu–Lo–Ray–Xu–Schürmann for connected reductive groups and the disconnected O₂ₙ-type groups in their framework. The rank of the adjoint nilpositive operator on the Weil-fixed space computes orbit dimension. Split dual groups SO₆ and SO₅ give strict Pyasetskii closure inequalities under adjoint transfer. [Working Hypothesis 13.4 and Remark 13.5](https://arxiv.org/abs/2611.03342v1)

## Consequences for the untwisted dual

Under the standing hypotheses of [BZSV v1](https://arxiv.org/abs/2409.04677v1), §3 supplies the coefficient argument on the separating homogeneous cover used in §4.4. Restriction retains distinct lines and the boundary cotangent terms can be handled separately.

- **Proposition 4.7.1** gives a regular nilpotent in the dual moment image for untwisted inputs, with no $P(X)=B$ condition.
- **Proposition 5.1.13** gives $c_2(V)=0$ modulo two after pullback to the simply connected cover of the derived group over $\mathbb C$ when $P(X)=B$. This is Definition 5.1.12.

Both arguments now avoid Conjecture 4.3.16 as an assumption. [Preprint 31](../31-whittaker-twisted-bzsv/) handles distinguished twists for the second conclusion.

## Prior work and scope

Fu's Theorem 3.4 proves ordinary symplecticity, including the §4.4 construction, and proves maximality and color multiplicity one on separating homogeneous central torus covers. Fu also treats minuscule and Weyl-path crossings and identifies the K8, K17 and K21 coefficients. Sakellaridis–Wang establish the equal-dual-group crystal result. The two-level proof here applies directly to the untwisted §4.3 lattice with its free-direct-summand hypothesis on the even-sphere colors. [Fu, Hexagon 2612.00365v1](https://hexagonmath.org/2612.00365v1), [Sakellaridis–Wang, Theorem 7.1.9](https://doi.org/10.1090/jams/990), [BZSV, §4.3](https://arxiv.org/abs/2409.04677)

Hazeltine–Lo's Corollary 2.13 gives the Pyasetskii closure inequality. Ciubotaru–Okada's Proposition 3.2 gives unipotent reduction and their Theorem 4.2 gives Arthur-orbit rigidity. [Hazeltine–Lo](https://arxiv.org/abs/2604.11049v1), [Ciubotaru–Okada](https://arxiv.org/abs/2610.16931v1)

## Python Verification

The standard-library checks use exact rational arithmetic. The sweep covers 73 specified realizations, 532 weight records, and 250 labeled crossings, with character, multiplicity, and malformed-datum controls. The classification catalog records the five KVS tables and their rules. The ABV check computes orbit and conormal ranks, including the two strict adjoint-transfer examples.

```sh
cd verify
python3 -B sweep_kvs.py
python3 -B check_abv.py
```

Use `python3 -B sweep_kvs.py --json` to export the weights and `--datum PATH` to replay an input array. To check the bundled catalog against [the source of KVS, arXiv:math/0505102v2](https://arxiv.org/src/math/0505102v2), run `python3 -B extract_kvs.py --check /path/to/classif_xxx2.tex` from `verify/`.

## Build

```sh
tectonic -X compile paper.tex
```

## Citation

```bibtex
@misc{Leen2026TwoLevelWeightConnectivity,
  author = {Leen, David},
  title = {{Two-Level Weight Connectivity, Linear Lowering Crossings in Relative Langlands Duality, and Orbit-Dimension Stability for Vogan Varieties}},
  howpublished = {Preprint, \url{https://github.com/dleen/math/blob/main/preprints/29-two-level-weight-structure-bzsv/paper.pdf}},
  year = {2026}
}
```
