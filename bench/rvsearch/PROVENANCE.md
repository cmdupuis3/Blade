# Where each algorithm comes from

One row per algorithm in the search. `[Pn]` marks the same step in `rvsearch.blade`,
`rvsearch.f90` and (where it appears) `reference.py`. Sources were opened on 2026-12-22
unless the row says otherwise.

**Origin** is one of
- *published*: taken from the cited source as it stands;
- *re-derived*: a published result, worked out again here in the form the code uses;
- *derived here*: worked out for this program. That is a statement about where our formula
  came from, **not** a claim that nobody published it before; see "Novelty".

| Tag | Step | Origin | Source | What was checked, and how |
|---|---|---|---|---|
| P1 | Activity in several series as combinations of one latent process G and its derivative: RV = Vc G + Vr G', log R'HK = Lc G, BIS = Bc G + Br G' | published | Rajpaul, Aigrain, Osborne, Reece & Roberts 2015, MNRAS, arXiv:1506.07304, eqs. 14-16; the physical idea (FF') is Aigrain, Pont & Zucker 2012, MNRAS, arXiv:1110.1034 | equations read |
| P2 | G as a sum of damped oscillators at the rotation period and its half | published ingredients, our mixture | kernel: Foreman-Mackey, Agol, Ambikasaran & Angus 2017, AJ, arXiv:1703.09710, eq. 26. Delisle et al. 2022 (P5) use a Matern-3/2 term plus two oscillators; **we leave the Matern term out**. One quality factor for both terms is our simplification | kernel read; the mixture in Delisle et al. seen only through a summary |
| P3 | The oscillator as a linear system with state (G, G'), exact over any gap | re-derived | Jordan, Eyheramendy & Buchner 2021, arXiv:2109.10685, eq. 25; the general link between Gaussian processes and state space is Hartikainen & Sarkka 2010 (IEEE MLSP; bibliographic record seen, paper **not opened**) | derived from the kernel, with G' in units of each oscillator's own frequency, so the stationary covariance is the identity times the variance; tested through P4: the dense covariance is built from the kernel, not from this matrix |
| P4 | Likelihood, and K^-1 times a vector, in time linear in the epochs: Kalman filter forwards, adjoint of the filter backwards | re-derived | Kalman 1960 (textbook, not opened). Linear-cost likelihoods for these kernels: Foreman-Mackey et al. 2017 (above); several series at once: S+LEAF, Delisle, Hara & Segransan 2020, A&A 638, A95, arXiv:2004.10678 (abstract read), and P5's paper | dense `numpy.linalg` inverse: likelihood and chi^2 agree to 3e-14 |
| P5 | Periodogram with correlated noise: at each frequency refit offsets and slope, add a sinusoid **to the RVs only**, report half the drop in chi^2 (z0) | published | z0 for a general covariance: Delisle, Hara & Segransan 2020, A&A 635, A83, arXiv:2001.10319. With several series sharing G and G' as the noise: Delisle, Unger, Hara & Segransan 2022, A&A 659, A182, arXiv:2201.02440, sect. 5.3 (read through a summary). The white-noise ancestor with a floating mean: Zechmeister & Kurster 2009, A&A 496, 577, arXiv:0901.2573 (abstract read) | dense projection at all 4096 frequencies: sum and peak agree to 4e-14 |
| P6 | Absorbing the activity series before the scan | **derived here** | derivation below | the RV block of K^-1 rebuilt from the absorbed form agrees with the dense inverse to 9e-14, entry by entry |
| P7 | exp(i w t) for every frequency as a product of two tables (block x lane) | derived here from the angle-sum identity | standard identity; no source consulted | covered by the P5 check |
| P8 | Fitting the eleven noise parameters by differential evolution, current-to-pbest/1/bin with the best 6 of 64, no archive, F = 0.6, CR = 0.9, reflection at the bounds | published | Storn & Price 1997, J. Global Optimization 11, 341-359, doi:10.1023/A:1008202821328 (bibliographic record checked). Current-to-pbest: Zhang & Sanderson 2009 (JADE), IEEE Trans. Evol. Comput. 13(5), 945-958, doi:10.1109/TEVC.2009.2014613 (bibliographic record and abstract checked, the paper **not** opened); we take only its mutation rule, not its parameter adaptation. F, CR, the 6 and the reflection rule are our choices | Blade and Fortran reach the same parameters to 2e-15; the result beats the likelihood of the true parameters (56.7 against 40.7), though 63.4 can be reached (README.md) |
| P9 | False-alarm bound for the peak | published | Baluev 2008, MNRAS 385, 1279, arXiv:0711.0330, eqs. 5 and 21; correlated noise: Delisle et al. 2020 (A83), eqs. 7-12 and table 1. We use the diagonal weighting of eq. 12 with the RV block of K^-1, not the full eq. 8, and the scanned band in place of [0, f_max] | Blade against Fortran only; **no Monte Carlo test yet** |
| - | Random numbers | this repository | `lcg`, bench/README.md | exact in Int64 in both languages |

## P6: absorbing the activity series

A planet moves only the RVs, so the scan needs only the RV-RV block of K^-1, for the joint
covariance K of all the series. Run the Kalman filter on a column that is e_n in the RV at
epoch n and zero in the other series. With S the innovation covariance, H the mixing
matrix, K_n the gain, A_n the transition and c = (1, 0, 0):

    x_{n+1} = F_n x_n + u_n e_n        F_n = A_n (I - K_n H),   u_n = A_n K_n c
    e' K^-1 e = sum_n (c e_n - H x_n)' S_n^-1 (c e_n - H x_n)
              = sum_n x_n' W_n x_n - 2 e_n w_n . x_n + r_n e_n^2

with W = H' S^-1 H, w = H' S^-1 c, r = c' S^-1 c. Carry the quadratic term backwards with
L_n = W_n + F_n' L_{n+1} F_n, starting from zero after the last epoch. The sum telescopes to

    e' K^-1 e = sum_n e_n (delta_n e_n + 2 alpha_n . x_n)
    delta_n = r_n + u_n' L_{n+1} u_n       alpha_n = F_n' L_{n+1} u_n - w_n

F, u, delta and alpha do not depend on the frequency and are computed once. The scan then
costs the same per frequency and epoch for one activity series, three or ten. With a complex
column e = exp(i w t), one pass gives both sums the test needs: e^H K^-1 e and e^T K^-1 e.

## Novelty

- The **statistic is not new**: scanning RVs against a joint activity model is in Delisle et
  al. 2022. Do not present it as Blade's.
- P6 was not in any page read for this program, but the search was short. S+LEAF's own source
  and documentation could not be reached, and its scan may do the same thing. Treat P6 as
  "new to us" until someone checks that code and the state-space literature.

## Code and licences

All code here was written from the formulas above. No source of `celerite` (MIT) or of
`spleaf` / `kepmodel` (EUPL 1.2, per their PyPI pages) was opened, copied or translated.
Written by Claude (Opus 5.6), 2026-12-22. The star is synthetic
(`reference.py make`, seed 20261222): no observatory data is used.
