# [The Addition Defect on a Collatz Orbit](paper.pdf)

**Frobenius Specialization and Differential Transcendence**

David Leen · December 12, 2026 · Preprint 39 · [CC BY 4.0](../LICENSE)

[TeX](paper.tex) · [Metadata](zenodo.json) · [Finite checks](verify/verify_all.py)

## The question

The Teichmüller lift to Fontaine's period ring at two preserves multiplication. What becomes of the addition in $3x+1$? The defect $E_x=[3x]+1-[3x+1]$ generates the untilt ideal for every positive odd $x$. Taking the quotient $E_x/E_1$ before specialization gives one unit with rational, first-order and radical readings along the Frobenius orbit.

Use the actual shortcut time $t_i$ of the $i$th odd departure $x_i$, beginning at the first odd state. At the first positive shift the resulting primitive is the elementary series
$$
 F_1(z)=\sum_{i\ge0}\frac{x_i-1}{3x_i+1}\frac{z^{t_i+1}}{t_i+1}.
$$

## Main results

Theorem 1.1 proves the same trichotomy at every integral Frobenius shift. On a hit at one the primitive is polynomial. On a nonunit eventual cycle it is D-finite and transcendental. On a nonrepeating path it satisfies no algebraic differential equation over $\mathbb C_2(z)$.

Theorems 5.2 and 6.1 give a separate arithmetic test. Under a separation condition on denominator primes, a polynomial differential equation forces one polynomial in the Euler derivative to clear denominators outside a finite set. Simultaneous interpolation excludes that clearing on any escape, yielding differential algebraic independence of a countable family of rational observations.

The inverse shifts recover Kummer fields of the actual vertices. Their relative degrees have an exact Smith formula, although they split completely at the two distinguished primes. Section 8 recovers the division clock on independent blocks from the [trace tensor product formula](../38-product-formula-trace-tensors/).

## Scope

The paper applies established local perfectoid theory. It makes no assumption about a global shtuka construction. Only the central transcendence-degree identity in Section 7 uses the stated OpenAI hypothesis on logarithms. The main trichotomy, isolated-prime argument and simultaneous independence do not require that hypothesis, abc or Vojta.

These are written arguments for review. **Collatz remains open.** An algebraic equation for the primitive at just one shift would suffice, but no such equation is proved to exist for an arbitrary positive seed. Section 9 gives counterexamples to two possible routes to it.

## Reproduction

~~~sh
python3 -B verify/verify_all.py
tectonic -X compile paper.tex
~~~

The standard-library checks cover finite Smith images, Frobenius power identities, quadratic units, affine root separation, polynomial interpolation and the approximation controls. They do not verify a period ring or an infinite-orbit assertion.

## Citation

~~~bibtex
@misc{Leen2026AdditionDefect,
  author = {Leen, David},
  title = {{The Addition Defect on a Collatz Orbit: Frobenius Specialization and Differential Transcendence}},
  howpublished = {Preprint 39, \url{https://github.com/dleen/math/blob/main/preprints/39-frobenius-addition-defect/paper.pdf}},
  year = {2026}
}
~~~
