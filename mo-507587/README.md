# How steep can a square-symmetric wave get?

## What the question asks

Imagine a rippled surface that looks the same in a mirror and after a quarter turn. If we limit how fine its ripples can be and keep its height between −1 and 1, how steep can it get? The proposed inequality says square symmetry lowers the steepest possible horizontal slope. [Original MathOverflow question](https://mathoverflow.net/questions/507587)

## A wave that exceeds the proposed limit

Blend a horizontal wave with a vertical copy. At each point a weight between 0 and 1 decides how much of each wave to show. Swapping the two coordinates swaps their weights, which gives the combined picture its symmetry. At one point the weight selects the horizontal wave exactly where its slope is steepest.

With $C_n(t)=\cos(2\pi n t)$, take

```math
w(x,y)=\frac{2+C_2(y)-C_2(x)}{4},\qquad f(x,y)=w(x,y)C_7(x)+(1-w(x,y))C_7(y).
```

The blend stays between −1 and 1. Its frequency radius is at most $7+2=9$. At $(1/4,0)$ the horizontal derivative is $14\pi$, about **44.0**. The proposed ceiling is $9\sqrt{2}\,\pi$, about **40.0**. Lean checks these facts against the merged statement, including its Fourier-support definition.

The construction also answers the broader question on paper. Replace 7 by $N=4k+3$. The same point has slope $2\pi N$, and the frequency radius is at most $N+2$. Since $2\pi N/(N+2)$ approaches $2\pi$, every proposed constant below the classical $2\pi$ fails for some square-symmetric wave. The linked Lean theorem uses the explicit case $N=7$.

![The symmetric rippled surface and its steep horizontal section.](bernstein-square-wave.png)

[Listed problem](https://lefttosolve.com/p/mo-507587) · [Lean proof](https://github.com/cdev9/open-math-agents/blob/7825d3edfdf7b46f1c36eb6e834d3ecebeeb118e/proofs/mo-507587.lean) · [Official local checker receipt](verdict.json)
