# Counting tries at one exit by words

Can the affordable plays of the [one-exit slider stack](../spaces/slider_stack.md) be replaced by a finite list of words, one letter for each time the player turns back, so that the shape of the whole play space can be computed? **Partly set up, not carried out.** The words and their exact prices are settled below. The step that would turn them into a model of the play space is missing, and no homology of any such model was computed. The question that started this, what happens at extra allowance three, is answered by a different method in [A second try at the exit adds nothing at first](second_try.md). This note records what the word description gives, where it agrees with that answer, and why its simplest form cannot be trusted from eight on.

Status:
* Lemma 1, the exact price of a word with prescribed midpoint labels: written.
* Corollary 2, the list of words affordable at each allowance: written.
* The coarse word model and its predictions at three and at eight: draft. They are heuristic and prove nothing about the play space.
* A filtration by number of returns that computes the homotopy type: not obtained.

The model and notation are those of [When the slider accounts for every family of plays](slider_escape.md). The preset is $\theta$, the label complex is $F$ with reading $f$, exit progress is $q$, and $P_e$ is the space of plays of price at most $5+e$.

## Words of turns

A play starts at $q=0$ and ends at $q=1$. Look at its visits to the three levels $0$, $1/2$ and $1$ of $q$. By uniform continuity the level changes only finitely often. Between two consecutive runs of visits to $1/2$ the play visits $0$ or $1$, but not both. Call this a **low turn** $L$ if it visits $0$ and a **high turn** $H$ if it visits $1$. The play gets a word in $L$ and $H$, possibly empty. Visits to $1/2$ with no turn between them belong to one run. Visits to $0$ before the first run and to $1$ after the last run are not turns.

A word of length $n$ has $n+1$ runs of midpoint visits. Choose one visit in each run and let $u_0,\dots,u_n\in F$ be the labels there.

**Lemma 1.** Let a play have a word with $a$ low turns and $b$ high turns, and let $u_0,\dots,u_n$ be labels at chosen midpoint visits, one in each run. Its price is at least

$$
5+3a+5b+2|f(u_0)-\theta|+2\sum_{i\,:\,\text{turn }i\text{ is low}}|f(u_{i-1})-f(u_i)| .
$$

For every word and every choice of $u_0,\dots,u_n\in F$ some play attains this bound.

*Proof.* Cut the play at the chosen visits. The variations on the pieces add up. The sum of the variations of several coordinates is at least the variation of their sum.

Before the first chosen visit the entrance costs at least one, progress at least $1/2$ and the label coordinates at least one, since their sum goes from $0$ to $1$. The pair $(h,k)$ goes from $(\theta,1-\theta)$ to $(f(u_0),1-f(u_0))$, which costs at least $2|f(u_0)-\theta|$. Together this is $\tfrac52+2|f(u_0)-\theta|$.

On a piece with a low turn, progress goes from $1/2$ to $0$ and back and costs at least one. The label sum goes from $1$ to $0$ and back and costs at least two. The pair $(h,k)$ costs at least the distance $2|f(u_{i-1})-f(u_i)|$ between its ends. Together this is $3+2|f(u_{i-1})-f(u_i)|$.

On a piece with a high turn, progress costs at least one, the label sum at least two, and the sum $h+k$ goes from $1$ to $0$ and back, which costs at least two. Together this is $5$. The two labels do not enter.

After the last chosen visit progress costs at least $1/2$, the label sum at least one and $h+k$ at least one. Together this is $\tfrac52$. Adding the pieces gives the bound.

For equality, approach, slide to $f(u_0)$ and go to the midpoint with constant label $u_0$. At a low turn go back to $0$ with constant label $u_{i-1}$, slide straight to $f(u_i)$ and go to the midpoint with constant label $u_i$. At a high turn go on to $q=1$ with constant label $u_{i-1}$ and come back with constant label $u_i$. This is continuous because all label coordinates and the slider pair vanish at $q=1$. Finish with constant label $u_n$. Along a constant label every coordinate is monotone on each side of the midpoint, and every bound above is attained. $\square$

**Corollary 2.** A word with $a$ low turns and $b$ high turns occurs in $P_e$ exactly when $3a+5b\le e$. There are $\binom{a+b}{a}$ words with these numbers of turns.

*Proof.* Take all labels equal to the spine label at reading $\theta$ for the first statement. The letters may come in any order, which gives the second. $\square$

So only the empty word occurs below three. The words that first become affordable at each integer allowance are as follows.

| Allowance | First affordable words |
|---|---|
| 0 | empty |
| 3 | $L$ |
| 5 | $H$ |
| 6 | $LL$ |
| 8 | $LH$, $HL$ |
| 9 | $LLL$ |
| 10 | $HH$ |
| 11 | $LLH$, $LHL$, $HLL$ |

No other integer up to eleven adds a word. A play returns to $q=0$ after reaching $q=1/2$ exactly when its word contains $L$. So the plays with words $H,HH,\dots$ belong to the part $U_e$ of the [earlier note](slider_escape.md#the-exact-one-exit-statement), and every play with a return to the slider has extra price at least three. The word $HL$ is the trip to the far end, back to the slider and out again.

## Labels that leave no slack

Lemma 1 says which midpoint labels a word can carry when the allowance is used up exactly.

* **Word $L$ at three.** Both labels have reading $\theta$. They are otherwise independent. For a cone on $L_1$ whose base lies at the preset, this family contains all pairs in $L_1\times L_1$.
* **Word $LH$ at eight.** The first two labels have reading $\theta$. The third is arbitrary.
* **Word $HL$ at eight.** The first label has reading $\theta$. The second and third have a common reading, which can be anything from zero to one.

This agrees with [the second try](second_try.md#what-the-returning-plays-look-like-at-three), which finds the same pairs at three, and with its set $W$ at eight, which is a part of the third family.

## The coarse word model

The natural model takes, for each word, the space of label lists allowed by Lemma 1, and glues these spaces by the ways a turn can disappear.

1. **Lower the first attempt.** If the first turn is low, shrink the progress of the first attempt to zero. This forgets $u_0$. It is affordable since $|f(u_1)-\theta|\le|f(u_0)-\theta|+|f(u_0)-f(u_1)|$. The same works for the attempt between two consecutive low turns.
2. **Cancel a turn between equal labels.** If $u_{i-1}=u_i$ at a low turn, raise the turning point from $0$ to $1/2$. If they agree at a high turn, lower it from $1$ to $1/2$. The two labels become one. This is the cancellation of equal neighbors in a James construction or in a reduced word.

When both moves apply to the word $L$ with $u_0=u_1$, they belong to one triangle of plays with constant label, given by the top $r$ of the first attempt and the following low point $m$ with $0\le m\le r\le1/2$. All of them have extra price at most three if the label has reading $\theta$. A model must contain this triangle. Leaving it out creates a loop that is not there.

**At three the coarse model predicts no change.** Every label list of the word $L$ can be reduced by the first move, so the added family is a cylinder that collapses back onto the plays with the empty word. This agrees with Theorem 1 of the [second try](second_try.md), by which $P_e$ is contractible from two up to a definite value above three. It also rules out a tempting guess: a family of pairs with the topology of $L_1\times L_1$ does not add a suspension of that product, or of a smash product, at three.

The prediction is not a proof. The first move keeps the labels at the midpoints, but a play may change its label slightly beyond halfway. Lowering such an attempt at fixed labels can raise the price first. The [second try](second_try.md#checks-by-program) gives a play on a bare slider where this happens. So the model cannot be justified by applying the moves to actual plays. The continuous shortest prefixes of that note are needed instead.

**At eight the coarse model predicts a loop in stacks where none is proved.** Take $\theta=1$ and two points for the interval $[0,2)$. Then $F$ is a path from $v$ through the apex $A$ to $c$, with reading one at both ends and zero at $A$. The word $LH$ reduces by the first move. For the word $HL$ the first move is not available, because the first turn is high. The lists are $(u_0,u_1,u_2)$ with $u_0\in\{v,c\}$ and $f(u_1)=f(u_2)$. For fixed $u_0$ the pairs $(u_1,u_2)$ form a cone over the four points $vv,vc,cv,cc$ with its tip at $(A,A)$. The lists with $u_0=u_1$ or $u_1=u_2$ cancel. For $u_0=v$ these are the two arms to $vv$ and $cc$ together with the separate end $vc$. Collapsing them leaves one circle, formed by the arm to $vc$. For $u_0=c$ the arm to $cv$ gives one more. If everything below eight is contractible in the model, its first homology at eight has rank two.

The [second try](second_try.md) proves one such loop, the one with $u_0=v$, and only after three marks have been placed on the arm from $A$ to $v$. Its search by program finds turns cheaper than the coarse model allows when there are no marks or only two. In such a play the far attempt turns shortly before $q=1$, and the label changes while its total weight is small. The coarse model ignores these plays. It does not see the marks at all, since marks change neither the space $F$ nor its reading. So its count of two is not evidence for a second loop, and not even for the first one in the stack without marks. The mirror loop with $u_0=c$ is not covered by the proof in the second try, since the arm from $A$ to $c$ carries no marks.

## What was checked by program

Run `python -B partial/one_exit_model/midpoint_words.py`. It takes about two seconds. It confirms the number of words for up to four low and three high turns. For a bare slider it builds the constant-label play of every word with at most two low turns, at most two high turns and at most three turns in all, for three presets and all label lists with readings in quarters. All 12,915 prices agree exactly with Lemma 1. This checks the attained value only. The lower bound rests on the proof. The predictions of the coarse model were worked out by hand and were not checked by program.

## Open steps

* **The missing step.** A usable model must record labels beyond halfway together with their total weight, because that is where the cheap early turns live. One would add to each high turn the lists of simplices crossed beyond halfway, with the weights at the crossings, and price them as in the proof of Theorem 3 of the second try. A comparison map from $P_e$ to such a model, with a proof that it is a homotopy equivalence, was not found.
* **The next computation.** For $\theta=1$ and two points on $[0,2)$, compute the first homology of such a refined model at allowance eight, once without marks and once with marks $3/4,1/4,1/8$ on the arm to $v$. The second case has a proved loop and tests the model. The first case is open. Adding three marks on the arm to $c$ as well would test whether the mirror loop also survives. That needs a modified stack, since the construction subdivides only the spine side for a zero-sphere.
* **Between the two regimes.** For allowances from the end of the contractible stretch up to eight, the words are $L$, $H$ and $LL$. All their lists reduce in the coarse model, $L$ and $LL$ by the first move and $H$ by the earlier theorem on $U_e$. This suggests, without proof, that nothing survives there. The second try proves only that every homology class there dies after a further increase of the allowance.

## Sources

The coordinates, prices and the theorem on $U_e$ are in [When the slider accounts for every family of plays](slider_escape.md). The results at three and at eight are in [the second try](second_try.md). The comparison with reduced words refers to the James construction, [Hatcher, Algebraic Topology, section 4.J](https://pi.math.cornell.edu/~hatcher/AT/ATpage.html). No search of the literature was made for word models of price-bounded path spaces.
