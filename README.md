# The converse Lawvere problem

[Paper](paper.pdf) · [Lean statements](ConverseLawvereChallenge.lean) · [Lean proof](ConverseLawvere)

**Problem** ([Scott Garrabrant, 2017](https://www.alignmentforum.org/posts/5bd75cc58225bf06703753a9/formal-open-problem-in-decision-theory)): Is there a topological space X, in some convenient category, with a continuous surjection from X onto the space of continuous functions X → [0,1]?

**Partial answer:** we answer a version from the notes of the same post. There is a space X with a continuous h : X × X → [0,1] such that every continuous function X → [0,1] is h(x, ·) for some x. We have not answered the question as asked, where X lies in a convenient category (one where function spaces behave well).

## Details

- **With no extra assumptions:** there is a completely regular Hausdorff space X with such an h. This gives a continuous surjection onto the space of functions with the compact-open topology. We do not show that the function space of this X is an exponential object.
- **Not with such an h on a normal or Lindelöf space.** In particular, metrizable and σ-compact spaces have none. This does not by itself rule out a continuous surjection onto the space of functions with the compact-open topology.
- **Under the continuum hypothesis:** there is also a locally compact example, not Hausdorff. Its function space is an exponential object in the category of all topological spaces, by a standard fact. Whether ZFC alone gives a locally compact example is open.
- **Known before:** we found no earlier answer to either version. A [2020 preprint](https://arxiv.org/abs/2005.01563) states (Theorem 3.1) that ZFC proves that no example has a function space that is an exponential object. In the category of all topological spaces this is false, unless ZFC is inconsistent, because our locally compact space is such an example under the continuum hypothesis.
- **In Lean:** that no normal and no Lindelöf space has such an h, the completely regular Hausdorff example, and the locally compact non-Hausdorff example under the continuum hypothesis. The examples include the continuous surjections for the compact-open topology. The paper says what is outside the formalization.
- **Proofs by:** Claude Opus 5.6 and GPT-6.3 Astra. The paper says what each contributed. Not peer reviewed.

## Checking the Lean proof

[`ConverseLawvereChallenge.lean`](ConverseLawvereChallenge.lean) holds only the statements, so that is the file to read. To build the proof:

    lake exe cache get
    lake build

Schauder's fixed point theorem comes from [Tau Ceti](https://github.com/TauCetiProject/TauCeti). The first build compiles the part of it that is used, which takes a few minutes.

To check that the proof matches the challenge file and uses only the standard axioms (needs `bubblewrap`):

    lake comparator --config comparator.json

This is an experiment in using AI to solve and formalize open problems, and we may have missed earlier work. If you're working on this problem, or spot an error, please open an issue. The paper and the Lean code are released under the [Apache 2.0 licence](LICENSE).
