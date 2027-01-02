# When a longer puzzle erases a difference

[Checked Lean source](../../proofs/Interfaces.lean) · [Repeated route costs](../background/universal.md#the-single-extra-route-test) · [Ordered moves](partial_actions.md) · [Hidden controls](../background/universal_limits.md)

Two mechanisms can disagree after one stroke and agree forever after the second. The moves may even depend on their order. For a player who sees the steps along the way, the result needs a stronger test. We give that test for deterministic policies and prove why comparing only the successful routes can fail.

## Two studs behind a shutter

Start with one low stud and one high stud. A mechanism applies one common stroke to both. The sparse version can leave them alone, invert both heights, or lower both. The full version also has a stroke that raises both. The shutter opens only after an exact number of strokes. For this experiment the investigator sees just the final pair. Internal choices are unreported.

After one stroke only the full version can show two high studs. After two strokes the sparse mechanism can realize every possible **common transformation** of a height.

| Final effect | First stroke | Second stroke |
|---|---|---|
| Leave alone | Rest | Rest |
| Invert | Rest | Invert |
| Lower both | Rest | Lower |
| Raise both | Lower | Invert |

Inverting before lowering gives the opposite result to lowering before inverting. Despite that order dependence, the possible effects agree at **every length of at least two**. `Studs.evaluate`, `Studs.distinct`, `Studs.differs`, `Studs.two` and `Studs.agreement` check the Boolean action, noncommutation, separation and eventual agreement. Opening the shutter after the first stroke would restore the distinction. The proposition concerns a mathematical mechanism with concealed choices. It does not identify the two control menus or the number of ways to achieve each effect.

## Persistence for ordered products

A stage produces a record in a set $P$ or its extension $Q$, with $P\subseteq Q$. Join consecutive records by an associative operation. Write $P^k$ for all ordered products of exactly $k$ independent stage choices. Let $x\,R\,y$ mean that $y$ can stand in for $x$ for a stated purpose. Require reflexivity, transitivity and compatibility with joining, so $x\,R\,y$ and $u\,R\,v$ imply $xu\,R\,yv$. Write $A\leadsto B$ if each $x\in A$ has some $y\in B$ with $x\,R\,y$.

**Theorem** (`all_longer`). If $Q^k\leadsto P^k$ at one positive length $k$, the same holds at every length $k+d$, for $d\ge0$. Neither commutation nor a finite alphabet is needed.

**Proof.** For $k+1$ positions, replace the final $k$ by old choices, then expose the last old choice and replace the initial $k$.

$$
Q^{k+1}=Q Q^k\leadsto Q P^k\subseteq Q^k P\leadsto P^k P=P^{k+1}.
$$

Only the grouping changes. Compatibility makes both replacements valid inside the surrounding product. Transitivity and induction finish the proof. Lean's `Stages m P n` represents $n+1$ stages. The empty product would agree even for different singletons.

For [Soundings](../travel/budgets_lean.md), use vector addition and let $x\,R\,y$ mean $y$ costs at most $x$ in every coordinate. This proves persistence of existential budget agreement. The separate criterion for *finding* a sufficient length in [the route paper](../background/universal.md#the-single-extra-route-test) uses additional hypotheses. Its converse and the numerical cost law are outside this proof.

## From complete records to adaptive play

A record specifies all pairs $(h,a)$ at which the player issued command $a$ after public decision history $h$. Hidden state can affect the verifier's verdict. It must stay out of $h$ unless actually revealed. A deterministic policy $\pi$ retains the record precisely when $\pi(h)=a$ at every recorded decision. A guarantee requires at least one retained outcome and a passing verdict on every retained outcome.

**Theorem** (`stable_policies`). In the ordered product theorem, impose two more conditions on every pair $x\,R\,y$.

1. Each public history and command required by $y$ is also required by $x$.
2. If $y$ passes, then $x$ passes.

At every length from $k$ onward, **exactly the same deterministic policies guarantee success** on the two products. The quantifier compares the two products at each length. The winning policy may depend on length.

Indeed, each compatible full outcome $x$ has a compatible sparse witness $y$. Thus a guarantee on the sparse side covers every full outcome. A sparse outcome is already a full outcome by inclusion. These two transfers also preserve nonemptiness in the needed directions. A cheaper witness alone need not satisfy condition 2. For worst-case upper budgets the witness used to bound a full outcome must be at least as costly, or one must prove the verdict implication separately.

**Different command interfaces.** `filter` and `transfer` also handle one-way replacement between different record types. Decode a reference history from the available concrete history. Issue a concrete command based on that history and the reference prescription. A readback map must recover the prescription. Each required reference decision must have a corresponding concrete decision under these maps. The lifted policy then uses the same choice in worlds with the same public data. The one-way guarantee theorem explicitly requires a live concrete outcome. This is a sufficient certificate and need not exist for every valid substitution.

## Which information must survive the join?

`Updates.policies` instantiates the theorem with transformations of a state, executed in order. A replacement must agree on **every input**, including any record carried into the fragment. Read the decisions and verdict from the resulting state. A state can retain a whole public transcript, an internal register and explicit refusal outcomes. To use this on [Passing Bay](partial_actions.md#measuring-a-moving-schedule), carry the register as well as the disk order. The two serial orders there give different register readings. The Lean theorem does not verify the disk geometry or the continuous register formula.

Two checked failures delimit the result.

- **Testing only at the initial state.** Start a bit low. One device can only invert it. Another can invert it or set it high. Both finish high after one step. After two, only the second can still finish high (`Updates.at_start` and `Updates.after_two`). A single state could not distinguish total transformations by their endpoints.
- **Keeping only successful commands.** A reliable box accepts either button. A hidden selector accepts only its matching button. Both commands can succeed, and each fixed setting is individually solvable. With one blank report, every deterministic policy wins on the reliable box and none guarantees success on the selector. `Selector.same_success`, `each_setting` and `separates` prove this. `one_setting` and `one_button` establish minimality for one irreversible decision with individually solvable settings. See the [hidden-selector and adaptive shutter experiments](../background/universal_limits.md#two-commands-separate-a-route-from-a-guarantee).

## Scope of the certificate

The caller must supply genuine complete outcomes and public histories. Include failures, deadlock, nonreturn and infinite play when applicable. If stages share hidden state, encode its effect in the product and prove the product describes precisely the permitted compositions. Any physically impossible join needs a defined treatment. The proof does not infer valid joins from endpoint pictures, decide which events are observable, verify a control protocol's termination, or preserve probabilities and multiplicities. No finiteness of the record space or bound on policy memory is assumed.
