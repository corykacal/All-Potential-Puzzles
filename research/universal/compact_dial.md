# One setting for every compact subset of a box

Fix $n\ge1$. There is one mathematical mechanism in three-dimensional space with a scalar setting $t$ and $n$ output readings. **Every compact subset of $[0,1]^n$ occurs exactly as the allowed readings for some fixed setting.** At that setting the readings determine every moving body uniquely and continuously. A continuous motion in the specified subset therefore has a unique physical path in the ideal model, with the same entire visible history.

The assumptions matter here. We allow arbitrary continuous profiles, exact touching, ideal planar and interval guides, and real-valued settings with no precision limit. A finite number of bodies can carry infinitely much geometric information. The theorem gives neither a finite description for arbitrary input sets nor a practical way to dial them in. In particular this is a theorem about configuration sets and histories. It does not supply all possible dynamics, costs of manipulating hidden bodies or information available to a player.

## The closed-set compiler

Let $m\ge2$ and let $A$ be any compact subset of $I^m$, $I=[0,1]$. If nonempty use $F(u)=\min(1,\operatorname{dist}(u,A))$. For empty $A$ take $F=1$. The [Kolmogorov superposition theorem](https://webdoc.sub.gwdg.de/ebook/serien/e/sfb611/342.pdf#page=2) gives continuous univariate functions with

$$F(u)=\sum_{q=0}^{2m}\Phi_q\left(\sum_{i=1}^m\psi_{qi}(u_i)\right).$$

Only compact input ranges are needed. For each $q$ use one binary gate to combine the first two inner contributions and one gate per remaining input to add its contribution. Apply $\Phi_q$ as part of the last gate of that chain. For $m=2$ it is already part of the first. Add the $2m+1$ results with $2m$ gates. Each function can be defined over the full rectangle of input wire bounds. Extend a univariate function by clamping outside its required interval when necessary. Scale all nonconstant intermediate ranges affinely to the unit interval. For the final wire use the original $[0,1]$ scale and clip its function there, which changes no compatible output.

The [profile construction](profile_gate.md) uses
$$g=(2m+1)(m-1)+2m=2m^2+m-1$$
gates and at most $m+2g=4m^2+3m-2$ moving bodies. Fix the output at zero. The remaining configurations are homeomorphic to $A$ by projection, with continuous inverse given by circuit evaluation. In particular the lifting property includes paths, families of paths and variation constraints on observed inputs. For $m=1$ a single gate can repeat the input and ignore the second copy.

## Using a fixed set of profiles

Let $m=n+1$ with primary inputs $(t,x)$. Number the closed dyadic subcubes of $I^n$ by increasing resolution, taking a fixed order within each level. For a bit sequence $b$ put $t(b)=\sum_{j\ge1}2b_j3^{-j}$. These parameters form a Cantor set and every bit is continuous in its relative topology.

Allow $(t(b),x)$ if at each resolution at least one cube containing $x$ has bit one. At each fixed resolution this is a finite union of products of closed sets, so the whole relation is compact. Given a compact set $X$, put a one exactly on cubes meeting $X$. All of $X$ is allowed. Every allowed $x$ is within $2^{-l}$ in sup norm of $X$ at every resolution $l$, so belongs to $X$. All zeros give the empty set.

Build the compiler once for this relation. Pinning $t$ means retaining only configurations with that setting throughout a play. The player still controls $x$. No code bits are mechanical state variables. Thus for example a universal scalar-output mechanism uses at most twenty moving bodies in this count. This simple version has disconnected settings. The parameter cannot move between two Cantor addresses along a continuous path. The [sweep theorem](dial_sweep.md) connects the settings while proving an unavoidable travel penalty. The [smooth version](smooth_dial.md) confines the fine detail to one stationary face and identifies a sharp threshold on derivative growth.

## Why finite algebraic surfaces cannot do this

If the finitely many solids, guides and readouts are semialgebraic, the full relation between $t$ and the readings is semialgebraic. Joint restrictions, interior intersection and moving poses use polynomial equalities, inequalities and quantification over real variables. Apply [real quantifier elimination](../background/motion.md) also to all hidden coordinates. Allowing arbitrary real constants in a fixed finite formula does not change this argument.

Set all but the first reading to zero. After elimination only finitely many polynomials in $t,x_1$ occur. For each $t$ discard the polynomials identically zero in $x_1$ after substituting their constant truth values. All other signs are constant between consecutive roots. The number of isolated allowed values in $[0,1]$ is therefore bounded by two plus the sum of the degrees in $x_1$, independently of $t$. A universal device would need arbitrarily large finite sets on that line. This also rules out a fixed semialgebraic design with any fixed finite number of real settings. The argument concerns the whole feasible set at the specified readings.

## Comparison

[King](https://arxiv.org/pdf/math/9811138#page=3) gives a classical exact configuration-space result for cabled linkages and compact quasialgebraic sets. [Braun and Griebel](https://webdoc.sub.gwdg.de/ebook/serien/e/sfb611/342.pdf) discuss the superposition theorem and its constructive interpretation. Our combination trades unrestricted profile detail for a fixed number of connected solids in the guide model. This is a mathematical existence statement. It does not show that a digital generator can encode all compact sets or that the entire mechanism survives physical tolerance. There is no Lean, fabrication or priority claim here.
