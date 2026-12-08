# [The mean relative maximum of Collatz trajectories](paper.pdf)

David Leen

Published on Zenodo: 2026-10-17 (v1.0) · DOI: [10.5281/zenodo.23429555](https://doi.org/10.5281/zenodo.23429555) · License: CC BY 4.0

## Summary

For $K=\lfloor\log_2 N-2\log_2\log N\rfloor$, the mean relative maximum over starts $1\le n\le N$ is $C_*K+O(1)$ through $K$ shortcut steps, $2C_*K+O(1)$ through the corresponding ordinary blocks ending at $D_K(n)$, and $\frac87 C_*K+o(K)$ through $K$ literal ordinary steps. The paper derives and certifies $C_*=0.1088143659107095891994442509010271\ldots$ via a tilted ballot walk and Spitzer's identity. It includes measurements at $N=2^{14},2^{16},2^{18},2^{20}$.

The finite-horizon result yields a logarithmic lower bound for the all-time mean, which tends to infinity and answers Jarvis's Question 1.

## Build

```sh
tectonic -X compile collatz-mean-maximum.tex
mv collatz-mean-maximum.pdf paper.pdf
```

## Citation

```bibtex
@misc{Leen2026_collatz_mean_maximum,
  author = {Leen, David},
  title = {{The mean relative maximum of Collatz trajectories}},
  year = {2026},
  publisher = {Zenodo},
  doi = {10.5281/zenodo.23429555},
  url = {https://doi.org/10.5281/zenodo.23429555}
}
```
