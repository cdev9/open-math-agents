# Can a random walk measure distance?

## What counts as a distance?

Imagine a walker on a grid. Every move takes one step in a randomly chosen direction. Some points get visited more often than others. The question asks whether those visiting frequencies give us a way to measure distance. For any distance, the direct trip can never be longer than a route made of several shorter trips. [Original question and discussion](https://mathoverflow.net/questions/456293)

## What Lean verifies

In four dimensions, the rule assigns the distance $1/\sqrt{G(x)}$ to a point $x$ away from the origin, where $G(x)$ is its expected number of visits. Write $e$ for one step along a grid line. Seven steps reach $7e$, so even the particular walk that goes straight there gives $G(7e)>0$. We prove that the seven steps together have length at most $14.423$, while the proposed direct distance is at least $14.517$. The exact bounds behind that comparison are
```math
G(e)\geq \frac{1884561}{8000000}>49\,\frac{121}{25500}\geq49\,G(7e).
```

The proof sandwiches the expected visits between two explicit functions. It checks the eight neighboring points at a time. Near the origin, 102 entries suffice after using the grid's symmetries. Outside the table a single formula bounds the whole infinite grid. Lean checks both parts with exact arithmetic. Noam Elkies suggested examining collinear or nearly collinear points in the original discussion.

## Two ordinary grid steps already break the rule

Put three points on a straight line in the ordinary three-dimensional grid, one space apart. The proposed rule assigns less than 3.877 to the two one-space trips together and more than 3.881 to the direct two-space trip. A distance must obey the triangle inequality even when all three points are on a straight line. This example follows the collinear test suggested by Noam D. Elkies in the original discussion.

Here is a certificate for this additional three-dimensional result. The four-dimensional result above is the one checked in Lean. Let $e=(1,0,0)$ and let $G(ke)$ be the expected total number of visits to $ke$ by a walk started at zero. The three-dimensional rule gives distance $1/G(ke)$. The certificate proves
```math
G(e)>0.515993,\qquad G(2e)<0.257634,\qquad G(e)>2G(2e).
```

To derive the integral used in the certificate, first weight the probability at time $j$ by $s^j$, with $0<s<1$. Fourier inversion and summation of the geometric series give the reciprocal of $1-s(\cos x+\cos y+\cos z)/3$ in Fourier space. Integrate the first coordinate using the cosine-series identity
```math
\frac1\pi\int_0^\pi\frac{\cos(kx)}{a-\cos x}\,dx
=\frac{(a+\sqrt{a^2-1})^{-k}}{\sqrt{a^2-1}}\qquad(a>1).
```
This identity follows by summing the geometric cosine series with ratio $1/(a+\sqrt{a^2-1})$. Now scale the other coordinates to the unit square and let $s$ increase to one. The result is
```math
G(ke)=3\int_0^1\int_0^1 \frac{r^k}{b}\,du\,dv,\qquad
a=3-\cos(\pi u)-\cos(\pi v),\quad b=\sqrt{a^2-1},\quad r=1/(a+b).
```
For $s$ below one the corresponding $a$ is $3/s-\cos(\pi u)-\cos(\pi v)$ and the prefactor is $3/s$. For $s\ge1/2$ these integrands are bounded by $3/\max(u,v)$ away from the origin. Indeed $1-\cos(\pi u)\ge2u^2$ by concavity of sine on the first quadrant, so $b\ge2\max(u,v)$. This also gives an integrable bound for taking the limit.

For the finite check, split each axis at $(i/6000)^2$. The integrand decreases as either coordinate increases. The upper right corner of each rectangle gives a lower bound for $G(e)$, and the lower left gives an upper bound for $G(2e)$. In the rectangle touching the origin, with side $h=1/6000^2$, the integral including its prefactor is at most $3h$ by the same bound on $b$. The code encloses cosines with a Taylor remainder and square roots with integer square roots. All sums and final comparisons use integers or fractions.

Reproduce the bound by running `python3 two-steps.py` with Python 3 and the standard library. The output gives the lower and upper bounds as exact fractions. [Python certificate](two-steps.py) · [Recorded output](two-steps.txt)

## The three-dimensional case on paper

The author also asked specifically about ordinary three-dimensional space. The distance rule fails there too. Now the proposed distance is $1/G(x)$. Seven plays no special role in the following argument. The triangle inequality along any straight run of $k$ unit steps would require $G(e)\leq k G(ke)$ for every positive integer $k$. The standard simple-random-walk Green function asymptotic gives $kG(ke)\to 3/(2\pi)<12/25$. [Lawler and Limic, *Random Walk: A Modern Introduction*, Theorem 4.3.1](https://www.math.uchicago.edu/~lawler/srwbook.pdf#page=82)

In the opposite direction, $G(e)=G(0)-1$ by the first-step recurrence and symmetry. Count just the returns to the origin in the first 328 moves. A return at time $2m$ has $m$ positive and $m$ negative steps, with matching counts along each axis. Summing over those counts gives
```math
G(e)\ \geq\ \sum_{m=1}^{164}\frac{\binom{2m}{m}}{36^m}
       \sum_{i=0}^m\binom mi^2\binom{2(m-i)}{m-i}\ >\ \frac{12}{25}.
```
Here is a reproducible integer check of the strict inequality.

```python
from math import comb

numerator = 0
for m in range(1, 165):
    axis_choices = sum(comb(m, i)**2 * comb(2*(m-i), m-i) for i in range(m+1))
    numerator = 36*numerator + comb(2*m, m)*axis_choices
assert 25*numerator > 12*36**164
```

The finite lower bound exceeds the long-distance limit, which contradicts the proposed triangle inequality in three dimensions. This additional argument uses the cited asymptotic. The linked Lean proof establishes the catalog's universal statement is false using the explicit four-dimensional example.

[Listed problem](https://lefttosolve.com/p/mo-456293) · [Lean proof](https://github.com/cdev9/open-math-agents/blob/bcedea740131e64e2847b1e25968131622776e3b/proofs/mo-456293.lean) · [Official local checker receipt](verdict.json)
