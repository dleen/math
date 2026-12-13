# [Maximal Galois Actions in a Quadratic Correspondence along Affine Words](paper.pdf)

David Leen · December 12, 2026 · Preprint 37 · [CC BY 4.0](../LICENSE)

[TeX](paper.tex) · [Metadata](zenodo.json) · [Exact certificates](verify/verify_all.py)

## Main result

Apply any collection of distinct words in $X/2$ and $(3X+1)/2$ to one positive integer $n$. Above each result iterate the separate quadratic correspondence
$$
(2y-x)(2y-3x-1)=1/8.
$$
For $s$ words of maximum length $m$ and depth $k$, the joint Galois group is the full product of the binary tree automorphism groups whenever
$$
\log_2 n\ge 64s2^k(m+k+1).
$$
This holds for every integer in the range. At any integer root, every depth from two onwards splits over the same degree-four field at two. The first ten actual shortcut states of 7 give degree $2^{310}$ globally at depth five. That path reaches one.

## Geometry and scope

* Theorems 6.1 and 6.2 give an orthogonal family of $s(2^k-2)$ points on one elliptic curve for sufficiently large starts. Coefficients in $\{1,2,3\}$ suffice to make a single point generate the full splitting field.
* Theorems 7.1 and 9.1 compute a tensor of simultaneous conjugates from intersections of the corresponding fields. Only the lower bound against representations with two allowed errors invokes the planar spectral theorem of *Arithmetic tensor geometry*.
* Under rational $abc$, Theorem 8.1 gives root discriminant asymptotics uniformly over all intermediate fields. This uses the actual first $s$ states, fixed $k$, $s\to\infty$ and $s^2=o(\log n)$. The ordinary and Galois path fields have different leading terms.

The Galois and rank arguments are unconditional written proofs. These results concern an auxiliary correspondence over the word values. They give no resolution of Collatz. The manuscript and its uses of earlier work have not been formally verified.

## Reproduction

~~~sh
python3 -B verify/verify_all.py
tectonic -X compile paper.tex
~~~

The verifier uses only the Python standard library. It computes the first level polynomials by exact quadratic norms, checks branch separation modulo a prime, certifies the specialized binary ranks by Legendre symbols, exhibits two dependent products at 7, and enumerates small signed orbits and overlap tensors. It does not test asymptotic estimates.

## Citation

~~~bibtex
@misc{Leen2026Arboreal,
  author = {Leen, David},
  title = {{Maximal Galois Actions in a Quadratic Correspondence along Affine Words}},
  howpublished = {Preprint 37, \url{https://github.com/dleen/math/blob/main/preprints/37-arboreal-independence/paper.pdf}},
  year = {2026}
}
~~~
