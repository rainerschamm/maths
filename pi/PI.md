# Pi

The quest for an accurate value for $\pi$ has occupied the imagination of countless philosophers and mathematicians. The Babylonians, Egyptians and Hindus have all managed to assign a moderately accurate value to $\pi$ long before the Europeans even realized that there is a problem; it has to be added though, that none of these early approximations really grasped the essence of $\pi$.

Today, $\pi$ pops up in nearly every branch of science and mathematics. The integral

$$
\int_{-\infty}^{\infty} e^{-x^2}\,dx = \sqrt{\pi}
$$

is for instance closely related to the *gaussian (normal) distribution* in statistics, while the *cauchy integral formula* in complex calculus is

$$
f(z_0) = \frac{1}{2\pi i}\int_\Gamma \frac{f(z)}{z - z_0}\,dz.
$$

Lastly the equation $e^{i\pi} + 1 = 0$ has excited many students of mathematics, since it connects five of our most important numbers $\{0, 1, i, e, \pi\}$ in one simple equation.

Although $\pi$ is related to many other topics, traditionally of course it is associated with the circle, and this is where our mathematical discussion will start. It should be noted, that the following assumes an ordinary *euclidean space*.

## 1. The length of a circle is $2\pi r$

Skipping the circle's geometric counterpart (points, lines and planes) we will now define a circle.

> **Definition.** Let $P$ be a point in a plane $M$, then for any real number $r > 0$ the set of all points $Q$ of the plane $M$ such that $PQ = r$, is called the circle (in $M$) with center $P$ and radius $r$.

While studying the circle, the question arises, whether it is possible to quantify the "length" of a circle. Everyday life suggests, that this is indeed possible, and has a clear meaning, for example the length of a side of tin used to make a coke can. Having this picture in mind we now seek out to fashion a mathematical definition for the length of a circle, that will coincide with its everyday meaning. In doing so, the need arises to first define a few other concepts, namely a *simple closed polygon* of $n$ sides, and its *perimeter*.

> **Definition.** A *polygon* is either a single point, or a finite sequence of line segments $(A_1A_2, A_2A_3, \ldots, A_{N-1}A_N)$.

> **Definition.** The *length* of a polygon is simply the sum of the lengths of its segments, or zero for the trivial case.

> **Definition.** A *simple closed polygon* of $n$ sides, is a polygon $(A_1A_2, A_2A_3, \ldots, A_NA_{N+1})$ with $A_1 = A_{N+1}$, that has no common points besides the obvious ones.

Such a simple closed polygon of $n$ sides will be denoted as $(A_1, A_2, \ldots, A_N)$, while the length of a simple closed polygon is called its perimeter. From now on all polygons mentioned will be assumed to be simple closed polygons.

Now consider a polygon $(A_1, A_2, \ldots, A_N)$ inscribed into a given circle. Under the conviction, that a straight line is indeed the shortest distance between two points, it is not difficult to accept, that the yet to be defined length of this circle should at least be greater than the perimeter of the polygon. But for large values of $n$, in order to adhere to its everyday meaning, the length of the circle should not differ vastly from the perimeter of $(A_1, A_2, \ldots, A_N)$ either.

Without further ado, here is the full definition:

> **Definition.** If $P$ is the set of all perimeters of inscribed polygons of a circle $C$, then the length $L$ of $C$ is defined to be the *least upper bound* of $P$.

For completeness we should show, that $P$ has in fact a *supremum*, but this follows directly from the fact, that the perimeter of every circumscribed polygon may act as an upper bound, and the supremum property of $\mathbf{R}$ *(Every nonempty set of real numbers that has an upper bound has a supremum in $\mathbf{R}$).*

So far so good, but in quest for a handy formula to calculate the length directly from a set of given parameters, we have to use a bit of intuition. As shown in fig. 1 to any polygon inscribed into any of two given concentric circles, a corresponding polygon may be inscribed into the other by assuring, that corresponding vertices and the center of the circles are collinear.

> **Lemma 1.** For corresponding polygons inscribed into concentric circles the ratio of perimeter to radius is the same.
>
> *Proof:* With reference to fig. 1 let $D$ be the center of two given circles, and polygon $(B_1, B_2, B_3, B_4)$ correspond to polygon $(A_1, A_2, A_3, A_4)$. Then since $DA_1A_2$ and $DB_1B_2$ are similar:
>
> $$
> \frac{A_1A_2}{DA_1} = \frac{B_1B_2}{DB_1} \iff \frac{A_1A_2}{r} = \frac{B_1B_2}{R}
> $$
>
> Similarly $\frac{A_2A_3}{r} = \frac{B_2B_3}{R}$, $\frac{A_3A_4}{r} = \frac{B_3B_4}{R}$ and $\frac{A_4A_1}{r} = \frac{B_4B_1}{R}$. If we now add the four equations, we see that $\frac{p}{r} = \frac{P}{R}$. This proof for 4 sided polygons can easily be generalized to any number, which completes the proof. **Q.E.D.**

In the light of the formula $\frac{p}{r} = \frac{P}{R}$ the nagging suspicion arises, that this could well be the definitive hint to what our circle length formula should look like. It appears, that the ratio of circumference to radius is the same for all circles. In order to prove this proposition, we need one more lemma:

> **Lemma 2.** Suppose $(A_1, A_2, \ldots, A_N)$ and $(B_1, B_2, \ldots, B_K)$ are polygons inscribed into the same circle and the set of vertices $\{A_1, A_2, \ldots, A_N\}$ is a subset of the set of vertices $\{B_1, B_2, \ldots, B_K\}$. Then the perimeter of $(A_1, A_2, \ldots, A_N)$ is less than or equal to the perimeter of $(B_1, B_2, \ldots, B_K)$.
>
> *Proof:* To any one segment of $(A_1, A_2, \ldots, A_N)$, say $A_IA_J$, there corresponds either one segment, say $B_EB_F$, such that $A_IA_J = B_EB_F$, or a polygon path $(B_EB_{E+1}, \ldots, B_{F-1}B_F)$ with $B_E = A_I$ and $B_F = A_J$. By iteratively applying the triangle inequality to $(B_EB_{E+1}, \ldots, B_{F-1}B_F)$ from the back, i.e. $B_{F-2}B_F \leq B_{F-2}B_{F-1} + B_{F-1}B_F$ and so on, it follows that $A_IA_J$ is less than the length of $(B_EB_{E+1}, \ldots, B_{F-1}B_F)$. Summing over all segments $A_IA_J$ we deduce that the perimeter of $(A_1, A_2, \ldots, A_N)$ is less than or equal to the perimeter of $(B_1, B_2, \ldots, B_K)$. **Q.E.D.**

We are now finally ready for the required proof:

> **Theorem.** The ratio of circumference to radius is the same for all circles.
>
> *Proof:* Consider two concentric circles $c$ and $C$ of radii $r$ and $R$ respectively, where $r < R$, and with circumferences $l$ and $L$. Let $e$ be any positive real number, then
>
> $$
> e > 0 \iff \frac{er}{2} > 0 \iff l - \frac{er}{2} < l
> $$
>
> Further since the length of $c$ was defined as the *supremum* of the set of all perimeters of inscribed polygons, it can be shown that a polygon $(A_1, A_2, \ldots, A_N)$ inscribed in $c$ exists such that the perimeter of $(A_1, A_2, \ldots, A_N)$ is larger than $l - er/2$. Now let $(A_1, A_2, \ldots, A_N)$ correspond to $(H_1, H_2, \ldots, H_N)$ inscribed in $C$. Similarly $L - eR/2 < L$, and a polygon $(B_1, B_2, \ldots, B_M)$ inscribed in $C$ exists such that its perimeter exceeds $L - eR/2$. As before let $(K_1, K_2, \ldots, K_M)$ inscribed in $c$ correspond to the polygon $(B_1, B_2, \ldots, B_M)$. Now define polygons $u$ and $U$ inscribed respectively in $c$ and $C$, in such a way, that the vertices of $u$ are members of the set $\{A_1, A_2, \ldots, A_N\} \cup \{K_1, K_2, \ldots, K_M\}$ and the vertices of $U$ are members of the set $\{B_1, B_2, \ldots, B_M\} \cup \{H_1, H_2, \ldots, H_N\}$. Firstly, the perimeter $p$ of $u$, by lemma 2 is not less than the perimeter of $(A_1, A_2, \ldots, A_N)$ so that
>
> $$
> l - \frac{er}{2} < p \iff \frac{l}{r} - \frac{e}{2} < \frac{p}{r} \iff \frac{l}{r} - \frac{p}{r} < \frac{e}{2}
> $$
>
> Similarly, the perimeter $P$ of $U$ satisfies $L/R - P/R < e/2$. But $u$ and $U$ are corresponding polygons, so that by lemma 1
>
> $$
> \frac{P}{R} = \frac{p}{r}
> $$
>
> Now
>
> $$
> \begin{aligned}
> \left| \frac{L}{R} - \frac{l}{r} \right| &= \left| \frac{L}{R} - \frac{P}{R} + \frac{p}{r} - \frac{l}{r} \right| \\
> &\leq \left| \frac{L}{R} - \frac{P}{R} \right| + \left| \frac{p}{r} - \frac{l}{r} \right| \\
> &\leq \frac{e}{2} + \frac{e}{2} = e
> \end{aligned}
> $$
>
> It should be added, that for this proof to apply in general, one should note that any two circles are always respectively *congruent* to two concentric circles. **Q.E.D.**

Now that we know that the ratio of circumference to radius is the same for all circles i.e. $l/r = k$ we can solve for $l$, and bingo $l = kr$. Traditionally $k$ is chosen to be $2\pi$. What is the value of $\pi$? This is exactly the question that caused endless frustration in the mathematical world. In the next chapter we will derive a recurrence relation that can be used to approximate $\pi$.

## 2. An approximation for $\pi$

In our approximation for $\pi$ we are guided mainly by the definition for the length of a circle, and our "new" parametrized formula, $l(r) = 2\pi r$. By choosing $r = 1$, we obtain $\pi = \frac{l(1)}{2}$. We thus only need to find half the length of the unit circle.

With regard to fig. 3 let $P_1P_2$ be any chord of the unit circle $C$. Now let $P_3$ be the point on $C$ such that $OP_3$ intersects $P_1P_2$ perpendicularly. For future convenience let $s(n) = P_1P_2$ and $s(n+1) = P_1P_3$. Keeping this in mind, the following formula can be readily verified:

$$
s(n+1) = \sqrt{\left( \frac{s(n)}{2} \right)^2 + \left( 1 - \sqrt{1 - \left( \frac{s(n)}{2} \right)^2} \right)^2}
$$

The introduced notation already implies that one would like to apply this formula iteratively. But this can be achieved quite simply, by for instance choosing $s(0) = \sqrt{2}$ as shown in fig. 4. Now $s(n)$ may be interpreted as the length of one side of a regular inscribed polygon of $2^{n+2}$ sides. With this in mind it appears natural to define

$$
u(n) = 2^{n+1} s(n)
$$

as *half the perimeter of a regular inscribed polygon* of $2^{n+2}$ sides.

It should be noted, that these formulas are already sufficient to approximate $\pi$ to any degree of precision. But for the sake of compactness, we will show how a single recurrence relation can be derived from the top two formulas:

$$
\begin{aligned}
u(n) &= 2^{n+1} s(n) \iff u(n-1) = 2^n s(n-1) \\
&\iff \left( \frac{s(n-1)}{2} \right)^2 = \left( \frac{u(n-1)}{2^{n+1}} \right)^2
\end{aligned}
$$

Now,

$$
\begin{aligned}
u(n) &= 2^{n+1} s(n) \\
u(n) &= 2^{n+1} \sqrt{\left( \frac{s(n-1)}{2} \right)^2 + \left( 1 - \sqrt{1 - \left( \frac{s(n-1)}{2} \right)^2} \right)^2} \\
u(n) &= 2^{n+1} \sqrt{\left( \frac{u(n-1)}{2^{n+1}} \right)^2 + \left( 1 - \sqrt{1 - \left( \frac{u(n-1)}{2^{n+1}} \right)^2} \right)^2}
\end{aligned}
$$

Although this formula seems very cumbersome it is actually quite easy to write a C++ or Pascal function to evaluate $u(n)$ for a given number of iterations.

## 3. Conclusion

If you find the results of Chapter 2 somewhat unsatisfying, then you are not alone. Firstly, the derived formula is horribly inefficient, and secondly, although we have a recurrence relation that converges to $\pi$, we would have preferred a closed expression that equals $\pi$. The first shortcoming is due to our rather primitive method, but the second is due to an intrinsic property of $\pi$. It turns out, that $\pi$ is not only *irrational*, but also *transcendental* (proofs can be found in libraries and on the internet). The fact that $\pi$ is transcendental i.e. not a root of an algebraic equation implies that no finite expression including the binary operators $+, -, *, /$ and powers with rational exponents could ever equal $\pi$.

All of this should not disturb us too much though, since there are "neat" formulas to express $\pi$ by as soon as one allows trigonometric functions ($\pi = 4\arctan(1)$) and secondly because for nearly any practical application an even moderately accurate value for $\pi$ has more significant digits than those of the measurements taken. If the need should arise though, tables with $\pi$ to several million digits have been compiled and can be found on the internet.

These gigantic tables have another application which makes them considerably less ludicrous. The digits of $\pi$ turn out to be an excellent source for *pseudorandom numbers*, i.e. their frequency of occurrence shows no pattern.

Finally $\pi$ on a lighter note: should you intend to join one of the several *Pi-Clubs* on the internet, for they request a member to be able to rattle down the first 1000 digits of $\pi$, this little crutch might just help you to get started: "How I want a drink, alcoholic of course, after the heavy lectures involving quantum mechanics!"

---

**Bibliography:** The textbook *Geometry* by Ballard was mainly used to write Chapter 1.
