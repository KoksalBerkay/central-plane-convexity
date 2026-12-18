# Random central planes can miss nonconvexity

Author: [Köksal Berkay Denktaş](https://orcid.org/0009-0008-9261-1007)

Preprint DOI: [10.5281/zenodo.25378812](https://doi.org/10.5281/zenodo.25378812)

This preprint disproves the conjecture in [Rademacher and Vempala (2004), §5](https://doi.org/10.1007/978-3-540-30538-5_39), also recorded as [Problem 2 of the 2007 AIM workshop](https://aimath.org/WWN/convexgeometry/convexgeometry.pdf). An explicit centrally symmetric quadratic tube is asymptotically **one half** away from convexity in relative symmetric-difference volume, while a full central section spanned by two independent uniform points is nonconvex with exponentially small probability.

In ambient dimension 501, the distance is greater than 49.9997%, and the nonconvex-section probability is less than 2 × 10⁻²⁴. For the specified parameter $\lambda=1/8$ the exact limiting $m$-th root of that probability is $4\sqrt{2}/9$, where $m$ is the ambient dimension minus one. The consequence applies to rejection based on finding a nonconvex sampled central section.

## Files and verification

- [Manuscript PDF](paper/Denktas%20-%20Random%20central%20planes%20can%20miss%20nonconvexity.pdf), [LaTeX source](paper/paper.tex) and `paper/tube-figure.tex`.
- `CentralPlane.lean` verifies the cleared scalar quadratic-form estimate, a discrepancy interval, supporting scalar identities, and the dimension-501 integer comparisons. `AXIOMS.txt` records the axiom audit. The real-vector argument, Gaussian tail bound, measure integration and exact exponential rate are proved in the manuscript.
- `check.py` reproduces the exact rational scalar and numerical checks, including determinant witnesses for the limiting rate.

Install Lean 4.36.0 and Python 3, then run `./check.sh` from the repository root. Set `LEAN` to override the Lean binary. To rebuild the article, run `pdflatex paper.tex` twice from `paper/` (AMS-LaTeX, Latin Modern and TikZ).

## License

[CC BY 4.0](LICENSE).
