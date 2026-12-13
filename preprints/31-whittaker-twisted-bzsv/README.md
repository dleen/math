# [Abstract Two-Level Weight Cuts and the Whittaker-Twisted Ben-Zvi--Sakellaridis--Venkatesh Conjecture](paper.pdf)

David Leen

December 2026 · Preprint 31 · CC BY 4.0

## Results

- **Theorem A** derives an integral weight cut from local mover rules and a strict separator. The cut consists of extremal lines, with arbitrary interior weight multiplicities. The theorem gives both action conventions for the crossing maps and an invariant alternating form.
- **Theorem B** proves the BZSV §4.3 coefficient conjecture in the distinguished Whittaker-twisted setting. The regular coefficient `F_alpha` controls old color orders in every added simple direction. For §4.4 it gives the boundary-augmented signed support and counts coincident colors after restriction, including the higher even-sphere labels.
- **Theorem C** computes geometric examples, including a proper dual subgroup with a higher even-sphere crossing, and the explicit cuts of both half-spin chiralities under the six Gan–Wang block restrictions. The half-spin cuts use specified sign weights.

## Consequences for the twisted dual

For $P(X)=B$ over $\mathbb C$, §4 proves [BZSV v1, Proposition 5.1.13](https://arxiv.org/abs/2409.04677v1) for the distinguished twisted input without assuming Conjecture 4.3.16. The mod-two vanishing of $c_2(V)$ is on the simply connected cover of the derived group of $\check G_{X,\Psi}$ (Definition 5.1.12). Added roots have no crossings. The two type-T labels count twice even if their weights coincide.

**Proposition 4.7.1 requires an untwisted input.** [Preprint 29](../29-two-level-weight-structure-bzsv/) gives that consequence. The principal $G_2$ example here has dual moment image zero, illustrating the warning in BZSV Remark 4.7.2.

## Prior work and scope

Preprint 29 proves the untwisted §4.3 theorem. Fu’s Theorem 3.4 proves symplecticity and uniqueness up to equivariant isometry for the ordinary cotangent coefficient, including its §4.4 boundary terms. On separating homogeneous covers Fu also proves maximality and color multiplicity one. The input in Theorem B is the distinguished additive torsor of BZSV. [Preprint 29](../29-two-level-weight-structure-bzsv/) · [Fu, Hexagon 2612.00365v1, December 3, 2026](https://hexagonmath.org/2612.00365v1) · [BZSV, version 1](https://arxiv.org/html/2409.04677v1#S4.SS3)

The symplectic `(3,3)` example refers to Gan–Wang §9.2.2, Theorem′ 9.5. Their §9.4.1 proposes the geometric half-spin family. Theorem C computes the restricted characters and their cuts. [Gan–Wang, version 2](https://arxiv.org/html/2309.08874v2#S9.SS2.SSS2)

## Python verification

The verifier uses exact rational arithmetic and the Python 3.12 standard library. It checks polynomial identities, characters, signed integral support, and crossing ranks. Run with assertions enabled.

~~~sh
python3.12 -B verify/verify_twisted.py
~~~

The final line is `All exact checks passed.`

## Build

~~~sh
tectonic -X compile paper.tex
~~~

## Citation

~~~bibtex
@misc{Leen2026WhittakerTwistedBZSV,
  author = {Leen, David},
  title = {{Abstract Two-Level Weight Cuts and the Whittaker-Twisted Ben-Zvi--Sakellaridis--Venkatesh Conjecture}},
  howpublished = {Preprint 31, \url{https://github.com/dleen/math/blob/main/preprints/31-whittaker-twisted-bzsv/paper.pdf}},
  year = {2026}
}
~~~
