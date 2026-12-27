# > What is Idirs programming language?

==**[Idris](https://www.idris-lang.org/) (commonly misspelled as "Idirs") is a general-purpose, purely functional programming language with full dependent types, designed by Edwin Brady to make type-driven development practical for real-world software engineering.**==

Unlike pure proof assistants such as Rocq or Lean (which historically prioritized theorem proving first and code extraction second), Idris is engineered from the ground up as a **systems-capable programming language** where types can depend on runtime values, allowing the compiler to verify complex program invariants at compile time.

---

1. Core Language Features

- **First-Class Dependent Types:** Types are first-class citizens that can be computed, passed to functions, and parameterized by values. For example, a length-indexed vector `Vect n a` encodes its exact length `n` in its type—making out-of-bounds indexing or concatenating vectors of mismatched lengths a **compile-time type error**.
- **Quantitative Type Theory (QTT — Idris 2):** Idris 2 introduces resource tracking directly into the type system via **multiplicities** (`0`, `1`, or unrestricted):
    - **`0` (Erased):** Proof terms and type-level indices exist only at compile time and are completely erased from the compiled binary, eliminating runtime overhead.
    - **`1` (Linear):** Values must be used _exactly once_, enabling safe in-place memory mutation, linear resource management (e.g., file handles, network sockets), and type-safe state machines.
- **Totality Checking:** Idris distinguishes between **total** functions (guaranteed to terminate on all well-typed inputs and cover every pattern-matching case) and **partial** functions. Totality checking ensures that compile-time type-level computations never loop infinitely and that proofs remain logically sound.
- **Interactive Type-Driven Editing:** Idris features built-in editor protocol support (for Vim, Emacs, and VS Code) that lets developers insert **typed holes** (`?hole`) and ask the compiler to automatically split cases, generate function skeletons, or search for valid expressions that satisfy the expected type.
- **Native Compilation Backends:** Compiles to efficient executables via **Chez Scheme** (default in Idris 2), Racket, C (RefC), or JavaScript.

---

2. Example: Type-Safe Vector Concatenation (`Vect`)

In standard languages, appending two lists has type `List a -> List a -> List a`. In Idris, the return type mathematically guarantees the resulting length is `n + m`:

idris

```
module Main

import Data.Vect

-- The type guarantees that appending a vector of length `n`
-- and a vector of length `m` yields a vector of length `n + m`.
append : Vect n a -> Vect m a -> Vect (n + m) a
append []        ys = ys
append (x :: xs) ys = x :: append xs ys

main : IO ()
main = printLn (append [1, 2])
-- Output: [1, 2, 3, 4, 5] (type: Vect 5 Integer)
```

请谨慎使用此类代码。

If you accidentally wrote `append (x :: xs) ys = append xs ys`, the Idris compiler would immediately reject the code because `Vect (k + m) a` does not unify with `Vect (S (k + m)) a`.

---

3. How Idris Compares to Related Languages

|Language|Primary Focus|Dependent Types?|Resource / Linearity Tracking|
|---|---|---|---|
|**[Idris 2](https://www.idris-lang.org/)**|General-purpose programming with type-driven verification|Full (first-class)|Built-in via **Quantitative Type Theory (QTT)** (`0`, `1`, unrestricted)|
|**Haskell**|Lazy functional programming & industrial ecosystem|Simulated (via `DataKinds`, `GADTs`, `TypeFamilies`)|Optional (`LinearTypes` extension)|
|**Lean 4**|Interactive theorem proving & metaprogramming|Full (Calculus of Inductive Constructions)|Reference-counted runtime (Perceus)|
|**Agda**|Constructive mathematics & dependent type research|Full (with induction-recursion)|Experimental (`--erasure`)|

3. How Idris Compares to Related Languages

---

4. Practical Use Cases

- **Protocol & State-Machine Verification:** Using linear types and indexed monads to ensure network protocols (like HTTP or TCP handshakes) cannot send messages out of order.
- **Domain-Specific Languages (DSLs) & Compilers:** Writing well-typed interpreters where invalid AST states are unrepresentable.
- **Verified Systems & Binary Parsing:** Ensuring parsers and device drivers respect exact bit-width and buffer-size invariants without runtime bounds checks.

If you'd like to explore Idris further, let me know:

A **code walkthrough** of **Quantitative Type Theory (linear resources & erasure)** or **state-machine protocols** in Idris 2How to **install Idris 2** and set up interactive type-driven editing in **VS Code**

# > list theory foundations of Idris2

==**The theoretical foundation of** [Idris 2](https://idris2.readthedocs.io/) **is Quantitative Type Theory (QTT)—a dependent type theory developed by Bob Atkey and Conor McBride that unifies full dependent types with substructural (linear) resource tracking via semiring-annotated variable multiplicities.**==

Unlike Idris 1 (which was based on Martin-Löf Type Theory with separate ad-hoc erasure analysis), Idris 2’s core language (**TTImp** / **Core TT**) embeds usage accounting directly into the typing judgment itself.

---

1. Core Type Theory: Quantitative Type Theory (QTT)

In QTT, every variable binding in a typing context carries a **multiplicity** (quantity) \(\rho \in \{0, 1, \omega\}\) drawn from a zero-one-many resource semiring:

- **0 (Erased / Compile-Time Only):** The variable is used zero times at runtime. It can appear freely inside types, proofs, and indices, and is guaranteed to be **completely erased** during compilation.
- **1 (Linear):** The variable must be consumed **exactly once** along every runtime execution path. This enables safe in-place memory updates, linear resource protocols (files, sockets, state machines), and zero-overhead abstractions without a separate borrow checker.
- **ω (Unrestricted):** Standard intuitionistic/functional behavior—the variable may be used zero, one, or arbitrarily many times.

Typing Judgment Structure

A QTT typing judgment has the form:  
\(\Gamma \vdash t:^{\sigma }A\)  
where:

- Γ maps each variable \(x_{i}\) to a type \(A_{i}\) **and** a multiplicity \(\rho _{i}\) (written \(x :^\rho A\)).
- \(\sigma \in \{0, 1\}\) tracks whether the term t itself is being type-checked in an **erased context** (σ = 0, such as inside a type signature) or a **runtime context** (σ = 1).
- **Type-level irrelevance of usage:** Inside types (where σ = 0), linear variables (1) can be referenced freely to state specifications without "consuming" their runtime resource budget.

---

2. Core Type-Theoretic Building Blocks

A. Dependent Function Types (Π-Types with Multiplicities)

Idris 2 generalizes standard dependent function types to **quantitative Π-types**:  
\((x:^{\rho }A)\rightarrow B\)

- \((x :^0 A) \to B\): An erased/implicit argument (often written `{0 x : A} -> B`), which cannot be inspected at runtime unless reconstructed.
- \((x :^1 A) \to B\): A linear function that promises to consume its argument x exactly once.
- \((x :^\omega A) \to B\): A standard unrestricted dependent function.

B. Dependent Pair Types (Σ-Types)

Dependent pairs `(x : A ** B)` (or `DPair`) encode existential quantification and subset/refinement types, where the type B of the second component depends on the value x of the first component.

C. Inductive Families & Equality (`=`)

- **Inductive Families:** Generalized algebraic data types indexed by values (such as `Vect : Nat -> Type -> Type` or propositional equality `(=) : a -> a -> Type`), governed by pattern matching with **unification** (dependent pattern matching à la Goguen, McBride, and McKinna).
- **Propositional Equality & UIP:** Idris 2 includes homogeneous (`===`) and heterogeneous (`~=~`) propositional equality with `Refl`, and assumes **Uniqueness of Identity Proofs (UIP)** / Streicher’s Axiom K (unlike Homotopy Type Theory, which rejects UIP).

D. Universe Hierarchy (`Type`)

To avoid **Girard’s Paradox** (`Type : Type` inconsistency), Idris 2 stratifies types into a **cumulative universe hierarchy** (\(\text{Type}_0 : \text{Type}_1 : \text{Type}_2 : \dots\)), automatically inferring and solving universe level constraints behind the scenes.

---

3. Operational & Logical Foundations

A. Curry-Howard Correspondence (Propositions as Types)

Following intuitionistic logic:

- Types correspond to logical propositions (A → B is implication, (x : A) → B is universal quantification ∀ x : A. B, \((x : A\ **\ B)\) is existential quantification ∃ x : A. B, `Void` is \(\bot \)).
- Programs correspond to constructive proofs, and type-checking verifies proof validity.

B. Totality, Productivity & Termination Checking

Because dependent types evaluate arbitrary expressions during type-checking, non-terminating functions would make type-checking undecidable and render the logic inconsistent (allowing proofs of `Void`). Idris 2 separates **total** functions from **partial** (`partial`) functions using:

- **Structural Termination:** Recursive calls must operate on strictly smaller subterms (via size-change termination analysis).
- **Coverage Checking:** Pattern matching must exhaustively cover all reachable constructors (excluding impossible cases via `impossible` patterns).
- **Productivity (Codata & Corecursion):** Infinite data structures (`Stream`, `Inf`) are checked for **guarded corecursion**, ensuring every recursive step produces a constructor in finite time.

C. Elaboration & Normalization by Evaluation (NbE)

- **Elaborator Reflection & TTImp:** High-level surface Idris 2 code (typeclasses/interfaces, `do`-notation, implicits, holes) elaborates into a small, well-typed core calculus (**TTImp** / **Core TT**). Idris 2 also exposes its elaborator monad (`Elab`) for type-safe metaprogramming.
- **Normalization by Evaluation (NbE):** During type-checking, Idris 2 evaluates open terms (terms containing free variables) into semantic values and quotes them back into normal forms to test definitional equality (βδιη-equivalence) efficiently.

---

Summary Table of Theoretical Pillars

|Theoretical Layer|Formal System / Mechanism|Role in Idris 2|
|---|---|---|
|**Core Type System**|**Quantitative Type Theory (QTT)** (Atkey / McBride)|Combines dependent types with `{0, 1, ω}` linear/erasure tracking|
|**Logical Foundation**|**Intuitionistic Dependent Type Theory + UIP**|Enables constructive proofs via Curry-Howard without HoTT complexity|
|**Data & Proofs**|**Inductive Families & Dependent Pattern Matching**|Expresses indexed data (`Vect n a`) and equality proofs (`Refl`)|
|**Consistency**|**Cumulative Universes + Size-Change Totality**|Prevents `Type : Type` paradoxes and non-terminating proofs|
|**Type-Checking Engine**|**Normalization by Evaluation (NbE) & Unification**|Decides definitional equality and solves implicit/index constraints|

Summary Table of Theoretical Pillars

If you'd like to dive deeper into any of these theoretical foundations, let me know:

**How QTT's typing rules work formally** (specifically how semiring addition and scaling handle linear variables across function application and case splits)**Key academic papers** on Idris 2's theory (such as Bob Atkey's _Syntax and Semantics of Quantitative Type Theory_ and Edwin Brady's _Idris 2: Quantitative Type Theory in Practice_)**Comparison with Lean 4 / Agda / Rocq** at the core type-theory level (e.g., QTT vs. Calculus of Inductive Constructions vs. Induction-Recursion)

# > list materials/papers/books/articles of Idris2, including theory, programming, applications, from foundamental to advanced topics.

**A curated roadmap of the most important books, foundational papers, tutorials, and advanced research articles for **Idris 2**—progressing from practical dependent programming to Quantitative Type Theory (QTT) and real-world applications.**

---

1. Books & Comprehensive Tutorials (Fundamentals -> Intermediate)

- **[Type-Driven Development with Idris](https://www.manning.com/books/type-driven-development-with-idris)** (Edwin Brady, Manning, 2017)
    
    - **Focus:** The canonical introductory textbook on dependent programming in Idris. While written for Idris 1, ~90% of the concepts (interactive hole-driven editing, `Vect`, indexed state machines, `Dec` equality, views) transfer directly to Idris 2.
    
- **[Official Idris 2 Documentation & Tutorial](https://idris2.readthedocs.io/en/latest/tutorial/index.html)**
    
    - **Focus:** Essential reading for Idris 2’s syntax, package manager (`pack` / `ipkg`), Chez Scheme/Racket backends, and specifically the **[Multiplicities Tutorial](https://idris2.readthedocs.io/en/latest/tutorial/multiplicities.html)**, which introduces `0` (erased) and `1` (linear) bindings in practice.
    
- **[The Little Typer](https://www.google.com/search?kgmid=%2Fg%2F11gh06f17w&q=list+materials%2Fpapers%2Fbooks%2Farticles+of+Idris2%2C+including+theory%2C+programming%2C+applications%2C+from+foundamental+to+advanced+topics.+the+little+typer)** (Daniel P. Friedman & David Thrane Christiansen, MIT Press, 2018)
    
    - **Focus:** Written by one of Idris’s core contributors (Christiansen), this Socratic dialogue builds intuition from scratch for dependent types, induction, propositional equality, and eliminators before diving into full Idris syntax.
    
- **[Functional Programming in Idris 2](https://www.manning.com/) / Community Guides (e.g., Stefan Höck's _Idris 2 Tutorials_)**
    
    - **Focus:** Practical modern Idris 2 patterns, including `Control.Monad.State`, `Data.Vect`, `Data.SortedMap`, theorem proving, and building standalone CLI/web apps on the Chez Scheme backend.
    

---

2. Core Theory & Language Design Papers (Foundations of QTT & Idris 2)

- **[Idris 2: Quantitative Type Theory in Practice](https://arxiv.org/abs/2104.00480)** (Edwin Brady, _ECOOP 2021_)
    
    - **Focus:** The definitive paper on Idris 2. Explains how QTT (`0`, `1`, `ω` multiplicities) drives compile-time erasure, linear resource tracking (`%World` in `IO`, linear `L` monad), and type-safe concurrent session types, while documenting Idris 2's self-hosting compiler architecture.
    
- **[Syntax and Semantics of Quantitative Type Theory](https://bentnib.org/quantitative-type-theory.html)** (Bob Atkey, _LICS 2018_)
    
    - **Focus:** The formal mathematical foundation underlying Idris 2. Fixes earlier issues with integrating linearity and dependent types by separating type-level usage (σ = 0) from term-level runtime usage (σ = 1), and provides a categorical/realizability semantics.
    
- **[I Got Plenty o’ Nuttin’](https://personal.cis.strath.ac.uk/conor.mcbride/PlentyO-CR.pdf)** (Conor McBride, _WadlerFest 2016_)
    
    - **Focus:** The original conceptual paper that introduced the idea of tracking resource usage (`0`, `1`, `ω`) inside dependent types, explaining why `0`-usage variables are necessary for types to inspect values without consuming them at runtime.
    
- **Idris, a General-Purpose Dependently Typed Programming Language: Design and Implementation** (Edwin Brady, _JFP 2013_)
    
    - **Focus:** Covers the elaboration architecture (`TT` core language), high-level tactics/unification, typeclass resolution, and how surface syntax elaborates into a small dependently typed core—concepts that remain central to Idris 2's `TTImp` elaborator.
    

---

3. Compiler Internals, Metaprogramming & Type-Checking

- **[Elaborator Reflection: Extending Idris in Idris](https://docs.idris-lang.org/en/latest/elaboratorReflection/elabReflection.html)** (David Christiansen & Edwin Brady, _ICFP 2016_)
    
    - **Focus:** Explains Idris's metaprogramming system (`Language.Reflection` and the `Elab` monad), allowing users to write custom tactics, derive typeclass instances, and manipulate `TTImp` syntax trees directly inside Idris.
    
- **[Normalization by Evaluation for Dependent Types](https://www.google.com/search?kgmid=%2Fm%2F02x22jr&q=list+materials%2Fpapers%2Fbooks%2Farticles+of+Idris2%2C+including+theory%2C+programming%2C+applications%2C+from+foundamental+to+advanced+topics.+normalization+by+evaluation+for+dependent+types)** (David Christiansen)
    
    - **Focus:** A clear, implementation-oriented tutorial on **Normalization by Evaluation (NbE)**—the exact algorithm Idris 2 uses to evaluate open terms and check definitional equality during type-checking.
    
- **[The papers Package in Idris 2](https://idris-lang.org/Idris2/papers/)** (Idris 2 Official Docs / GitHub)
    
    - **Focus:** Executable Idris 2 formalizations of classic PL papers, including _Auto in Agda_ (proof search via reflection), _Dependent Tagless Final_, and _Coinductive Formalization of the SECD Machine_.
    

---

4. Advanced Applications (Concurrency, Protocols, Quantum, Verified Systems)

- **Session Types & Concurrent Protocols**
    
    - Included in **[Idris 2: Quantitative Type Theory in Practice](https://arxiv.org/pdf/2104.00480)** (Section 4–5): Shows how linear channels (`Send`, `Recv`, `Close`, `fork`) enforce deadlock-free, protocol-compliant concurrent communication at compile time.
    - **[Programming and Reasoning with Algebraic Effects and Dependent Types](https://www.type-driven.org.uk/edwinb/papers/effects.pdf)** (Edwin Brady, _ICFP 2013_): Shows how indexed algebraic effects model stateful protocols (file handles, network sockets, state machines).
    
- **Quantum Computing**
    
    - **[Type-Safe Quantum Programming in Idris](https://link.springer.com/chapter/10.1007/978-3-031-30044-8_19)** (Liliane-Joy Dandy, Emmanuel Jeandel, & Vladimir Zamdzhiev, _ESOP 2023_)
        - **Focus:** Uses Idris 2's QTT linearity (`1`-multiplicity) to enforce the **no-cloning theorem** for quantum bits and dependent types to verify unitary circuit semantics.
    
- **Verified Compilers, Parsers, and State Machines**
    
    - **Intrinsic Typing & Verified Interpreters:** Leveraging dependent types to write intrinsically typed ASTs and interpreters (eliminating runtime type errors by construction, as seen in Idris 2's `Language.IntrinsicTyping` examples).
    - **Verified Protocol & State-Machine Implementations:** Using linear state transitions (`Door`, `ATM`, HTTP/SMTP state machines) where invalid state transitions fail to type-check.
    

---

Suggested Reading Order

1. **Start practical:** Read _Type-Driven Development with Idris_ alongside the **Idris 2 Multiplicities Tutorial** while building small exercises with `Vect` and linear types.
2. **Understand the core:** Read Edwin Brady’s **ECOOP 2021 paper** (_Idris 2: Quantitative Type Theory in Practice_) and Bob Atkey’s **LICS 2018 paper** (_Syntax and Semantics of Quantitative Type Theory_).
3. **Go deep into internals & domains:** Study **Elaborator Reflection** / **NbE**, then explore domain applications like **session types** or **type-safe quantum programming**.

If you'd like to tailor this further, let me know:

- **Your primary goal** (e.g., learning practical Idris 2 programming, studying QTT formalism/semantics, or building verified concurrent protocols)
- **Whether you'd like a structured study plan or a downloadable Markdown/PDF reading list**

# > a study plan as Markdown with week-to-week agenda and reading list for all the goals


## Comprehensive Idris 2 Study Plan: From Foundations to Quantitative Type Theory & Verified Applications

**Duration:** 16 Weeks (Paced at ~10–12 hours/week)  
**Scope:** Practical Dependent Programming, Quantitative Type Theory (QTT) Formalism, Compiler Internals (NbE & Elaborator Reflection), and Verified Systems/Protocols.

---

### Curriculum Overview

| Phase | Weeks | Core Focus | Primary Outcomes |
| :--- | :--- | :--- | :--- |
| **Phase 1** | Weeks 1–4 | Practical Idris 2 & Dependent Programming | Interactive hole-driven development, indexed data (`Vect`), views, `Dec` equality, and totality |
| **Phase 2** | Weeks 5–8 | Quantitative Type Theory (QTT) & Resource Tracking | Semiring multiplicities (`0`, `1`, `ω`), formal QTT typing rules, linear state machines, and `%World` I/O |
| **Phase 3** | Weeks 9–12 | Compiler Internals, NbE & Metaprogramming | Normalization by Evaluation (NbE), `TTImp` core calculus, and `Elab` reflection tactics |
| **Phase 4** | Weeks 13–16 | Advanced Applications & Verified Systems | Linear session types, intrinsically typed interpreters, algebraic effects, and quantum circuits |

---

### Phase 1: Practical Idris 2 & Dependent Programming (Weeks 1–4)

#### Week 1: Toolchain, Interactive Editing & Indexed Data
* **Topics:**
  * Setting up Idris 2 (`pack` package manager, `.ipkg` files, Chez Scheme backend, editor LSP integration).
  * Type-driven development workflow: holes (`?hole`), case splitting, expression search, and proof search.
  * First-class types, dependent function types (`Pi`-types), and length-indexed vectors (`Vect : Nat -> Type -> Type`).
* **Readings:**
  * *Type-Driven Development with Idris* (Edwin Brady), Chapters 1–3.
  * *Official Idris 2 Tutorial*: Sections on Getting Started, Types and Functions, and Interactive Editing.
* **Hands-On Milestone:**
  * Implement type-safe matrix transposition (`transposeMat : Vect m (Vect n a) -> Vect n (Vect m a)`) and length-preserving `zipWith` using interactive case-splitting and holes.

#### Week 2: Dependent Pairs (`Sigma`-Types), Views & Pattern Matching
* **Topics:**
  * Dependent pairs (`DPair` / `(x : A ** B)`) for existential quantification and dynamic-to-static lifting (e.g., reading a list from `IO` into a length-indexed `Vect`).
  * Custom views (`with` rule) and covering functions (e.g., `SnocList`, parity views, merge-sort split views).
  * Dependent pattern matching and unification (`impossible` patterns).
* **Readings:**
  * *Type-Driven Development with Idris*, Chapters 4–6 & 10 (Views).
  * *The Little Typer* (Friedman & Christiansen), Chapters 1–6 (for building intuition on eliminators and induction).
* **Hands-On Milestone:**
  * Implement a verified `SnocList` view and use it to write a structurally terminating list reversal and palindrome checker.

#### Week 3: Propositional Equality (`=`), Proofs & Decidability (`Dec`)
* **Topics:**
  * Curry-Howard correspondence in practice: `Refl`, `rewrite`, `replace`, `sym`, `trans`, and `cong`.
  * Uniqueness of Identity Proofs (UIP) and heterogeneous equality (`~=~`).
  * Decidable predicates (`Dec P` with `Yes prf` and `No contra`) and turning runtime checks into compile-time proofs.
* **Readings:**
  * *Type-Driven Development with Idris*, Chapters 8–9.
  * *The Little Typer*, Chapters 7–12.
* **Hands-On Milestone:**
  * Prove algebraic identities on `Nat` (`plusZeroRightNeutral`, `plusSuccRightSucc`, commutativity of addition) and implement a decidable vector membership predicate `isElem : DecEq a => (x : a) -> (xs : Vect n a) -> Dec (Elem x xs)`.

#### Week 4: Totality, Productivity & Codata
* **Topics:**
  * Why totality matters for logical consistency and decidable type-checking.
  * Size-change termination checking (`%default total` vs. `partial` and `covering`).
  * Coinductive types (`Stream`, `Inf`, `Delay`, `Force`), guarded corecursion, and modeling infinite interactive processes.
* **Readings:**
  * *Type-Driven Development with Idris*, Chapter 11 (Streams and Processes).
  * *Official Idris 2 Documentation*: Totality Checking and Codata guides.
* **Hands-On Milestone:**
  * Build a total, infinite interactive command loop (e.g., a fuel-bounded or `Inf`-guarded REPL) that separates pure state transitions from `IO` execution.

---

### Phase 2: Quantitative Type Theory (QTT) & Resource Tracking (Weeks 5–8)

#### Week 5: Multiplicities in Practice (`0`, `1`, `ω`)
* **Topics:**
  * The `{0, 1, ω}` zero-one-many semiring in Idris 2.
  * `0`-multiplicity (erased) arguments: compile-time proof/index witnesses guaranteed to have zero runtime footprint.
  * `1`-multiplicity (linear) bindings: enforcing single consumption across all branches, pattern matching on linear values, and unrestricted (`ω`) bindings.
* **Readings:**
  * *Official Idris 2 Tutorial*: Multiplicities (`0`, `1`, `ω`).
  * *I Got Plenty o’ Nuttin’* (Conor McBride, *WadlerFest 2016*).
* **Hands-On Milestone:**
  * Implement a linear array/buffer wrapper and a linear file handle API where forgetting to close a handle or using a closed handle results in a compile-time linearity error.

#### Week 6: Formal Syntax & Typing Rules of QTT
* **Topics:**
  * QTT typing judgments: `Gamma |- t :^sigma A` and the distinction between erased type-checking (`sigma = 0`) and runtime term-checking (`sigma = 1`).
  * Context scaling (`pi * Gamma`) and context addition (`Gamma_1 + Gamma_2`) across `Pi`-introduction, application, and case splits.
  * Why QTT resolves the historical tension between dependent types and linear types.
* **Readings:**
  * *Syntax and Semantics of Quantitative Type Theory* (Bob Atkey, *LICS 2018*), Sections 1–4.
* **Hands-On Milestone:**
  * Write a structured derivation note (or a small Idris 2 model of QTT contexts) demonstrating context splitting and `sigma = 0` vs. `sigma = 1` usage accounting on dependent pairs and `Pi`-types.

#### Week 7: QTT in Idris 2's Standard Library & Linear `IO`
* **Topics:**
  * How Idris 2 models `IO` under the hood using linear `%World` tokens (`PrimIO`).
  * The `L` (Linear) monad and `L1` for interleaving linear resource management with standard effects.
  * Erasure guarantees in code generation (inspecting compiled Chez Scheme output to verify `0`-erasure).
* **Readings:**
  * *Idris 2: Quantitative Type Theory in Practice* (Edwin Brady, *ECOOP 2021*), Sections 1–3.
  * Idris 2 `base` library source: `Control.Linear.LIO` and `PrimIO`.
* **Hands-On Milestone:**
  * Inspect the generated Chez Scheme code (`--cg chez`) for a function taking `0`-erased proofs and `1`-linear records to verify that erased arguments vanish at runtime.

#### Week 8: Type-Safe State Machines with Linear Types
* **Topics:**
  * Encoding finite state machines in types where state transitions consume the old state linearly (`1`) and return the new state.
  * Modeling real-world protocols (door locks, ATM authentication, HTTP request/response lifecycles, database transactions).
* **Readings:**
  * *Type-Driven Development with Idris*, Chapters 13–14 (adapted to Idris 2 linear multiplicities).
  * *Idris 2: Quantitative Type Theory in Practice*, Section 4.
* **Hands-On Milestone:**
  * Implement a type-safe vending machine or authenticated network connection state machine using linear state tokens so out-of-order operations cannot compile.

---

### Phase 3: Compiler Internals, NbE & Metaprogramming (Weeks 9–12)

#### Week 9: Surface Elaboration & The `TTImp` Core Calculus
* **Topics:**
  * How high-level Idris 2 syntax (interfaces, `do`-notation, implicit arguments, holes) elaborates into `TTImp` and Core `TT`.
  * Bidirectional type-checking (synthesis vs. checking modes) and constraint-based unification.
  * Cumulative universe hierarchy (`Type_0 : Type_1 : ...`) and avoiding Girard's Paradox.
* **Readings:**
  * *Idris, a General-Purpose Dependently Typed Programming Language: Design and Implementation* (Edwin Brady, *JFP 2013*), Sections 2–4.
  * *Idris 2: Quantitative Type Theory in Practice*, Section 6 (Self-Hosting Implementation).
* **Hands-On Milestone:**
  * Build a miniature standalone bidirectional type-checker in Idris 2 for a simply-typed or dependently-typed core calculus with `{0, 1, ω}` multiplicities.

#### Week 10: Normalization by Evaluation (NbE)
* **Topics:**
  * Why syntactic substitution is slow and error-prone during dependent type-checking.
  * Semantic domains (`Value`), closures, neutral terms (`Neutral` for stuck applications on free variables), `eval`, and `quote` (readback).
  * Deciding definitional equality (`beta-delta-iota-eta` conversion) via NbE.
* **Readings:**
  * *Normalization by Evaluation for Dependent Types* (David Thrane Christiansen).
  * Idris 2 compiler source (`Core.Normalise` and `Core.Value`).
* **Hands-On Milestone:**
  * Extend your Week 9 mini type-checker with a working NbE evaluator (`eval` and `quote`) supporting `Pi`-types, lambdas, applications, and `Nat` eliminators.

#### Week 11: Elaborator Reflection & The `Elab` Monad
* **Topics:**
  * Metaprogramming in Idris 2 using `Language.Reflection` and `%runElab`.
  * Inspecting goals, querying local contexts, constructing `TTImp` syntax trees programmatically, and generating typeclass instances automatically.
* **Readings:**
  * *Elaborator Reflection: Extending Idris in Idris* (David Christiansen & Edwin Brady, *ICFP 2016*).
  * *Official Idris 2 Documentation*: Elaborator Reflection section.
* **Hands-On Milestone:**
  * Write an `%runElab` macro that automatically derives `Eq` or `Show` instances (or solves simple associative-commutative equality goals) by inspecting datatype constructors.

#### Week 12: Executable Formalizations (`papers` Package)
* **Topics:**
  * Reading and running mechanized PL research directly in Idris 2.
  * Proof search automation via reflection (*Auto in Agda/Idris*) and coinductive abstract machines.
* **Readings:**
  * *The `papers` Package in Idris 2* (Official Idris 2 repository): study the formalizations of *Auto* and *Coinductive SECD Machine*.
* **Hands-On Milestone:**
  * Clone and build the Idris 2 `papers` repository, run the formalizations, and extend one example (e.g., adding a new instruction to the verified SECD machine).

---

### Phase 4: Advanced Applications & Verified Systems (Weeks 13–16)

#### Week 13: Linear Session Types & Deadlock-Free Concurrency
* **Topics:**
  * Binary session types (`Send`, `Recv`, `Select`, `Offer`, `Close`) enforced via linear channels.
  * Spawning concurrent processes (`fork`) where dual endpoints are guaranteed to follow complementary protocols without race conditions or leaks.
* **Readings:**
  * *Idris 2: Quantitative Type Theory in Practice* (Edwin Brady, *ECOOP 2021*), Section 5 (Concurrent Session Types).
* **Hands-On Milestone:**
  * Implement a multi-step client-server protocol (e.g., a typed arithmetic server or two-phase commit worker) using linear session types in Idris 2.

#### Week 14: Intrinsically Typed Interpreters & Compilers
* **Topics:**
  * Extrinsic vs. intrinsic typing: indexing AST nodes (`Expr : List Ty -> Ty -> Type`) by typing contexts and object-language types.
  * Writing a total, tagless evaluator (`eval : Env g -> Expr g t -> interpTy t`) that requires no runtime type tags or error cases.
  * Compiling intrinsically typed expressions to a verified stack machine.
* **Readings:**
  * *Programming Language Foundations in Agda* / Idris 2 `Language.IntrinsicTyping` examples.
  * *Typing Typed Lambda Calculus in Idris* (community tutorials & Idris 2 examples).
* **Hands-On Milestone:**
  * Implement an intrinsically typed simply-typed lambda calculus (STLC) with booleans, integers, and `let`-bindings, plus a total evaluator and a type-preserving compiler to a stack VM.

#### Week 15: Indexed Algebraic Effects & Verified Parsers
* **Topics:**
  * Modeling side effects and resource state transitions using indexed algebraic effects.
  * Total, terminating parsing with size-indexed parser combinators (avoiding left-recursion infinite loops via well-founded recursion).
* **Readings:**
  * *Programming and Reasoning with Algebraic Effects and Dependent Types* (Edwin Brady, *ICFP 2013*).
  * Idris 2 `contrib` libraries (`Text.Parser` and `Control.Eff` ports).
* **Hands-On Milestone:**
  * Build a verified, total parser for a small configuration or expression language that produces an intrinsically well-typed AST directly from input tokens.

#### Week 16: Domain Capstone — Type-Safe Quantum Circuits (or Custom Verified System)
* **Topics:**
  * Applying QTT's `1`-multiplicity to enforce physical conservation laws—specifically the **no-cloning theorem** in quantum computing—while using dependent types to verify unitary circuit dimensions.
  * Alternatively: building an end-to-end verified system (e.g., a verified binary protocol serializer/deserializer or verified smart-contract state machine).
* **Readings:**
  * *Type-Safe Quantum Programming in Idris* (Liliane-Joy Dandy, Emmanuel Jeandel, & Vladimir Zamdzhiev, *ESOP 2023*).
* **Hands-On Milestone:**
  * Complete a capstone project: implement a linear quantum gate simulator (Hadamard, CNOT, Pauli-X/Z) in Idris 2 where duplicating a `Qubit` fails to type-check, or complete your chosen verified systems project.

---

### Consolidated Master Reading List

#### Books & Core Documentation
1. **Edwin Brady** — *Type-Driven Development with Idris* (Manning, 2017)
2. **Daniel P. Friedman & David Thrane Christiansen** — *The Little Typer* (MIT Press, 2018)
3. **Idris 2 Core Team** — *Official Idris 2 Documentation & Multiplicities Tutorial* (`idris2.readthedocs.io`)
4. **Stefan Höck** — *Idris 2 Tutorials (Functional Programming, State, and Applications)*

#### Foundational Papers (QTT & Language Design)
5. **Conor McBride** — *I Got Plenty o’ Nuttin’* (*A List of Successes That Can Change the World*, WadlerFest 2016)
6. **Bob Atkey** — *Syntax and Semantics of Quantitative Type Theory* (*LICS 2018*)
7. **Edwin Brady** — *Idris 2: Quantitative Type Theory in Practice* (*ECOOP 2021*)
8. **Edwin Brady** — *Idris, a General-Purpose Dependently Typed Programming Language: Design and Implementation* (*Journal of Functional Programming*, 2013)

#### Compiler Internals, Metaprogramming & Mechanized Papers
9. **David Thrane Christiansen & Edwin Brady** — *Elaborator Reflection: Extending Idris in Idris* (*ICFP 2016*)
10. **David Thrane Christiansen** — *Normalization by Evaluation for Dependent Types*
11. **Idris 2 Contributors** — *The `papers` Package in Idris 2* (Executable formalizations of *Auto*, *SECD Machine*, and *Tagless Final*)

#### Advanced Applications
12. **Edwin Brady** — *Programming and Reasoning with Algebraic Effects and Dependent Types* (*ICFP 2013*)
13. **Liliane-Joy Dandy, Emmanuel Jeandel, & Vladimir Zamdzhiev** — *Type-Safe Quantum Programming in Idris* (*ESOP 2023*)
