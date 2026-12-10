# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Normal limits for Speyer’s g-polynomial of uniform matroids (Zhang–Zhao Conjecture 4.8)

## Original statement

    Let $d\colon\mathbb N\to\mathbb N$ be any sequence satisfying $1\le d(n)\le\lfloor n/2\rfloor$ for all sufficiently large $n$ and $d(n)\to\infty$. The normalized coefficients of $f_n(x)=g_{n,d(n)}(x)$ satisfy both the uniform central limit theorem and the uniform local limit theorem.
    
    $$
    \lim_{n\to\infty}\ \sup_{t\in\mathbb R}
    \left|\sum_{\substack{0\le k\le\deg f_n\\ k\le\mu_n+t\sigma_n}}
    p_n(k)-\Phi(t)\right|=0,
    $$
    
    $$
    \lim_{n\to\infty}\ \sup_{t\in\mathbb R}
    \left|\sigma_n p_n\bigl(\lfloor\mu_n+t\sigma_n\rfloor\bigr)-\varphi(t)\right|=0.
    $$

## Source or original work

    Rong Zhang and James Jing Yu Zhao, Analytic Properties of Speyer’s g-Polynomial of Uniform Matroids, arXiv:2408.15506v1 (28 August 2024).

## Definitions and assumptions

    For integers $n\ge 2$ and $1\le d\le n-1$, the uniform matroid $U_{n,d}$ has rank $d$ on $n$ elements. Its Speyer $g$-polynomial is
    $$
    g_{n,d}(x)=\sum_{i=1}^{\min(d,n-d)}
    \frac{(n-i-1)!}{(d-i)!(n-d-i)!(i-1)!}\,x^i.
    $$
    
    For $f_n(x)=g_{n,d(n)}(x)$ on the admissible rows, let $p_n$ be the normalized coefficient law and let $\mu_n,\sigma_n$ be its mean and standard deviation.
    $$
    p_n(k)=\frac{[x^k]f_n(x)}{f_n(1)},\qquad
    \mu_n=\frac{f_n'(1)}{f_n(1)},\qquad
    \sigma_n=\sqrt{\frac{f_n''(1)}{f_n(1)}+\mu_n-\mu_n^2}.
    $$
    
    Here $p_n(k)=0$ for integers $k<0$ or $k>\deg f_n$. Write $\Phi$ and $\varphi$ for the cumulative distribution function and density of the standard normal law.

## Source attribution

Authors: Rong Zhang, James Jing Yu Zhao

Location: arXiv:2408.15506v1, §4, Conjecture 4.8, printed and PDF p. 13. The integer rank domain and half-rank convention are in §1, pp. 1–2. The two limits and their normalization are in §4, pp. 8–9.

Zhang and Zhao prove the balanced-rank case in Theorem 4.1 and ask about arbitrary divergent ranks in Conjecture 4.8. The pinned TrureTuring result proves both limits for all eventually admissible divergent integer rank sequences.

Previous manuscript commit: `e34e5e8d5fed1c300f41b31572c40b913e1b1e8b`

## 中文题面

设 $d\colon\mathbb N\to\mathbb N$ 为任意秩序列，满足 $d(n)\to\infty$，且对充分大的 $n$ 有 $1\le d(n)\le\lfloor n/2\rfloor$。则 $f_n(x)=g_{n,d(n)}(x)$ 的归一化系数同时满足以下一致中心极限和一致局部极限。

$$
\lim_{n\to\infty}\ \sup_{t\in\mathbb R}
\left|\sum_{\substack{0\le k\le\deg f_n\\ k\le\mu_n+t\sigma_n}}
p_n(k)-\Phi(t)\right|=0,
$$

$$
\lim_{n\to\infty}\ \sup_{t\in\mathbb R}
\left|\sigma_n p_n\bigl(\lfloor\mu_n+t\sigma_n\rfloor\bigr)-\varphi(t)\right|=0.
$$
