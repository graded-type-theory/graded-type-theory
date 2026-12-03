------------------------------------------------------------------------
-- Code related to the paper "On Two-Sided Graded Type Theory" by
-- Oskar Eriksson.
------------------------------------------------------------------------

-- Note that Andreas Abel, Nils Anders Danielsson, Naïm Camille Favier,
-- Eve Geng, Gaëtan Gilbert, Ondřej Kubánek, Wojciech Nawrocki,
-- Joakim Öhman and Andrea Vezzosi have also contributed to the code and
-- some changes were made based on suggestions by anonymous reviewers.
--
-- The code also depends on some libraries:
--
-- * Agda's standard library, version 2.4.1.
-- * The builtin modules that are shipped with Agda 2.9.0.
--
-- When HTML code is generated from this file code is also generated
-- for the two libraries above, so URLs for their licences are
-- included here. At the time of writing the licence texts can be
-- found at the following URLs:
--
-- * https://github.com/agda/agda-stdlib/blob/v2.4.1/LICENCE
-- * https://github.com/agda/agda/blob/v2.9.0/LICENSE

module README where

import Configuration-types
import Configuration-types.Natrec

import Definition.Typed
import Definition.Typed.Inversion
import Definition.Untyped
import Definition.Untyped.NotParametrised

import Graded.Context
import Graded.Context.Properties.PartialOrder
import Graded.Heap.Product
import Graded.Heap.Reduction
import Graded.Heap.Untyped
import Graded.Modality
import Graded.Modality.Instances.Affine
import Graded.Modality.Instances.Bounded-distributive-lattice
import Graded.Modality.Instances.Bounded-distributive-lattice.Usage
import Graded.Modality.Instances.Erasure.Modality
import Graded.Modality.Instances.Erasure.Properties
import Graded.Modality.Instances.Linearity
import Graded.Modality.Instances.Nat
import Graded.Modality.Instances.Product
import Graded.Modality.Instances.Unit
import Graded.Modality.Instances.Zero-one-many
import Graded.Modality.Properties.Addition
import Graded.Modality.Properties.Equivalence
import Graded.Modality.Properties.Has-well-behaved-zero
import Graded.Modality.Properties.Meet
import Graded.Modality.Properties.PartialOrder
import Graded.Modality.Properties.Subtraction
import Graded.Mode
import Graded.Mode.Instances.Bounded-distributive-lattice
import Graded.Mode.Instances.Product
import Graded.Mode.Instances.Trivial
import Graded.Mode.Instances.Zero-one
import Graded.Mode.Instances.Zero-one-many
import Graded.Reduction
import Graded.Substitution
import Graded.Substitution.Properties
import Graded.Usage
import Graded.Usage.Inversion
import Graded.Usage.Properties
import Graded.Usage.Properties.Zero-one

import Tools.Algebra
import Tools.Fin

------------------------------------------------------------------------
-- Differences between the paper and the code
------------------------------------------------------------------------

-- The code does not follow the paper exactly.
-- A notable difference is that the formalization uses well-scoped
-- syntax. As explained below, several definitions are indexed or
-- parameterized over the number of free variables in scope. Such
-- conditions do not appear in the paper.
--
-- The formalization contains several features that are not
-- discussed in the paper. The most notable of these are:
--
-- * Σ-types with pattern matching (weak). The paper only includes
--   Σ-types with projections and η-equality (strong). Weak Σ-types are
--   excluded from the paper for brevity but the results hold also when
--   they are included.
--
-- * Unit types. There are two kinds of unit types, one with η-equality
--   (strong) and one with pattern matching (weak), corresponding to the
--   two kinds of Σ-types. These are excluded from the paper for brevity
--   but the results hold also when they are included.
--
-- * The empty type. The empty type is excluded from the paper for
--   brevity but the results hold also when it is included.
--
-- * Identity types. The formalization supports identity (equality)
--   types with the eliminators J and K (optionally). There is also an
--   eliminator []-cong related to erased equality proofs. We do not
--   discuss identity types in the paper but the results we present hold
--   also when they are included (for a certain class of grade
--   semirings).
--
-- * Recursion for natural numbers. The formalization supports recursion
--   over natural numbers in the form of the primitive recursive
--   eliminator natrec with a few different grade typing rules. We
--   do not include the eliminator in the paper but the results hold
--   also when it is included (for some of the possible grade typing
--   rules).
--
-- * Universe levels. In the paper, universe levels are restricted to be
--   (meta level) natural number literals. The formalization also
--   supports levels as terms of type Level. Some of our results have
--   only been proven in the case of only allowing level literals. In
--   particular, the abstract machine has not been designed with
--   evaluating terms of type Level in mind.
--
-- * Definitions. The formalization supports (opaque) definitions.
--   These are not discussed in the paper and some results are proven
--   under the assumption that there are no definitions.
--
-- * Quotient types. The formalization supports a form of quotient
--   types. These are not discussed in the paper and some of the results
--   in Section 4 have been shown under the assumption that quotient
--   types are not being used.

-- Another notable difference is that the formalization contains
-- parameters that make it possible to control whether certain features
-- should be included or not as well as choose what grade semiring and
-- mode monoid to use. The three most prominent parameters are
-- `Modality`, `IsMode`, and `Configuration`.
-- Parts of the presentation in the paper is done for certain
-- instantiations of these parameters as discussed below:

-- `Modality` controls the algebraic structure of grades. In the paper
-- this is called a "grade semiring".

Modality = Graded.Modality.Modality

-- `IsMode` controls the structure of modes (with respect to a given
-- grade semiring). In the paper this is called a "mode monoid".

IsMode = Graded.Mode.IsMode

-- The type "Type-configuration" controls the typing judgments and the
-- reduction relation.

Type-configuration = Configuration-types.Type-configuration

-- One can e.g. choose whether to allow strong and/or weak unit types as
-- well as binders of the form B_p^q, where p and q are grades and B is
-- "Π", "strong Σ" or "weak Σ".
--
-- If a term has a certain type ("Unit" or "B_p^q C D"), then this type
-- must be allowed by the Type-configuration:

Unit-allowed = Definition.Typed.Inversion.⊢∷Unit→Unit-allowed
ΠΣ-allowed   = Definition.Typed.Inversion.⊢∷ΠΣ→ΠΣ-allowed

-- In the paper, we restrict the theory to exclude some types but our
-- results hold also if such restrictions are removed. We do not
-- discuss these in the paper but again our results hold regardless of
-- whether they are allowed or not.

-- One can choose to allow a form of η-equality for the weak unit type.
-- Enabling this rule changes the definition of typing and reduction for
-- the weak unit element and the eliminator unitrec. The results
-- presented in the paper hold both with and without this kind of
-- η-equality but the semantics of the abstract machine are slightly
-- different.

η-for-Unitʷ = Configuration-types.Type-configuration.η-for-Unitʷ

-- One can choose whether the eliminators K and []-cong are allowed. We
-- do not include these in the paper but our results hold with them
-- enabled.

K-allowed =
  Configuration-types.Type-configuration.K-allowed
[]-cong-allowed =
  Configuration-types.Type-configuration.[]-cong-allowed

-- One can choose how opaque definitions are unfolded. Since we do not
-- discuss definitions in the paper this is of no consequence to our
-- results.

unfolding-mode =
  Configuration-types.Type-configuration.unfolding-mode

-- One can choose whether to allow equality reflection. We do not
-- discuss equality types in the paper so this is of no consequence in
-- that regard. The formalized results hold for closed terms when this
-- is enabled. For open terms some of our results are only shown with
-- equality reflection turned off.

Equality-reflection =
  Configuration-types.Type-configuration.Equality-reflection

-- A `Configuration` controls the grade typing relation.

Configuration = Configuration-types.Configuration

-- One can choose for some terms which grade annotations should be
-- allowed (for a given mode). For instance, one can do this for the
-- eliminators for weak Σ-types and the empty type.

Prodrec-allowed =
  Configuration-types.Configuration.Prodrec-allowed
Emptyrec-allowed =
  Configuration-types.Configuration.Emptyrec-allowed

-- If a certain term is well-typed then (with respect to a given
-- mode) then the term is allowed for that mode.

prodrec-allowed = Graded.Usage.Inversion.inv-usage-prodrec
emptyrec-allowed = Graded.Usage.Inversion.inv-usage-emptyrec

-- One can choose between three mutually exclusive grade typing rules
-- for natrec.

Natrec-mode = Configuration-types.Natrec.Natrec-mode

------------------------------------------------------------------------
-- Pointers to results from the paper
------------------------------------------------------------------------

-- The remainder of this file contains pointers to results from the
-- paper as well as some discussion about how the code relates to
-- the results in the paper, such as any additional differences to
-- those mentioned above and how the notation of the paper and the
-- formalization differs.

------------------------------------------------------------------------
-- 2: One-sided vs. Two-sided Graded Type Theory

------------------------------------------------------------------------
-- 2.1: Semirings of Grades

-- Definition 1: Grade Semirings.
--
-- Throughout the formalization, the word "modality" is used for what
-- we call a "grade semiring" in the paper.
--
-- The unit and zero grades are denoted 𝟙 and 𝟘 throughout the
-- formalization and in this file.

Grade-semiring = Graded.Modality.Modality

-- The partial order relation for grades.

_≤_ = Graded.Modality.Modality._≤_

-- The order is a partial order.

≤-partial-order = Graded.Modality.Properties.PartialOrder.≤-poset

-- Meet is decreasing.

∧-decreasingˡ = Graded.Modality.Properties.Meet.∧-decreasingˡ
∧-decreasingʳ = Graded.Modality.Properties.Meet.∧-decreasingʳ

-- Example 2: Trivial Grade Semiring.

trivialGradeSemiring = Graded.Modality.Instances.Unit.UnitModality

-- If 𝟙 ≡ 𝟘 then all grades are equal.

≡-trivial = Graded.Modality.Properties.Equivalence.≡-trivial

-- Example 3: Quantitative Grade Semirings.

-- The erasure grade semiring.

erasureGradeSemiring =
  Graded.Modality.Instances.Erasure.Modality.ErasureModality

-- The linearity grade semiring.

linearityGradeSemiring =
  Graded.Modality.Instances.Linearity.linearityModality

-- The affine types grade semiring.

affineTypesGradeSemiring =
  Graded.Modality.Instances.Affine.affineModality

-- The linear and affine types grade semirings are defined in the module
-- Graded.Modality.Instances.Zero-one-many which take a boolean module
-- parameter controlling how the partial order should be defined.

-- The "natural numbers" grade semiring.

natGradeSemiring = Graded.Modality.Instances.Nat.Nat-modality

-- For the linear and affine types grade semirings, ω is the least
-- grade.

ω≤ = Graded.Modality.Instances.Zero-one-many.ω≤

-- The grade partial order for the natural numbers is the usual order
-- for natural numbers but flipped

≤⇔≥ = Graded.Modality.Instances.Nat.≤⇔≥

-- Example 4: Security Lattice as a Grade Semiring

Bounded-distributive-lattice =
  Tools.Algebra.Bounded-distributive-lattice
Bounded-distributive-lattice-semiring =
  Graded.Modality.Instances.Bounded-distributive-lattice.modality

-- Several other examples of grade semirings are available in the
-- formalization.
-- See Graded/Modality/Instances.


------------------------------------------------------------------------
-- 2.2: Syntax and Typing

-- Figure 1

-- Grade
--
-- Grades are elements of the chosen grade semiring.

Grade = Graded.Modality.Modality

-- Term
--
-- The type of terms is indexed by a natural number, representing the
-- which free variables it may refer to. The representation of de Bruijn
--- indices (discussed above) ensures that no variable indices are
-- out-of-scope, making the syntax well-scoped.
--
-- The syntax defined in the formalization is the full syntax, including
-- terms which we do not discuss in this section or in the paper at all.
-- This includes for instance `natrec`, the eliminator for natural
-- numbers and the terms related to the Identity type (`Id`, `rfl`, `J`,
-- `K`, and `[]-cong`).
--
-- In the formalized syntax, Π and Σ-types have been merged. The
-- corresponding type constructor takes an argument of type `BinderMode`
-- which determines whether the term is a Π-type or a Σ-type (as well as
-- the strength in the latter case). This is done to aid the
-- formalization effort and reduce code duplication since the two types
-- can often be treated the same in proofs.

Term = Definition.Untyped.Term

-- de Bruijn index
--
-- In the formalization, de Bruijn indices are represented as the type
-- `Fin`, unlike the paper which uses `Nat`. This representation ensures
-- that the syntax is well-scoped since out-of-scope variable indices
-- cannot occur.

de-Bruijn-index = Tools.Fin.Fin

-- Universe level
--
-- As discussed above, we only support level literals in the paper.

Universe-level = Definition.Untyped.NotParametrised.Universe-level

-- Typing context
--
-- Like terms, typing contexts are well-scoped. The first
-- term in a context is closed and each consequent term (can) contain an
-- additional variable.

Con = Definition.Untyped.NotParametrised.Con

-- Grade context

Conₘ = Graded.Context.Conₘ

-- The type system
--
-- Like the syntax, the typing judgements are defined for the whole
-- language, including those terms which are not covered by this
-- section or the paper (though the type Type-configuration can be
-- used to exclude certain types).
--
-- The contexts used in these judgements are pairs of a typing context
-- as introduced above and a "definition context", containing the
-- available definitions. Since we do not cover definitions in the paper
-- we assume that this context is empty and thus exclude it from the
-- paper. Some of our results hold also when it is not empty while other
-- are only proven for the empty case.

-- Definition contexts

DCon = Definition.Untyped.NotParametrised.DCon

-- Context pairs

Cons = Definition.Untyped.Cons

-- Well-formed contexts

⊢_ = Definition.Typed.⊢_

-- Well-formed types

_⊢_ = Definition.Typed._⊢_

-- Well-formed terms

_⊢_∷_ = Definition.Typed._⊢_∷_

-- Definitional equality for types

_⊢_≡_ = Definition.Typed._⊢_≡_

-- Definitional equality for terms

_⊢_≡_∷_ = Definition.Typed._⊢_≡_∷_

-- The call-by-name, weak-head reduction relation.

_⊢_⇒_∷_ = Definition.Typed._⊢_⇒_∷_

-- The reflexive, transitive closure of the reduction relation.

_⊢_⇒*_∷_ = Definition.Typed._⊢_⇒*_∷_

------------------------------------------------------------------------
-- 2.3: One-Sided Grade Typing

-- Lifted operators and order relation to grade contexts.
--
-- The superscript ᶜ is used to differentiate between the operators for
-- grades and contexts. In the paper, the same notation is used for
-- both. Similar notation is used for some other definitions.

_+ᶜ_ = Graded.Context._+ᶜ_
_∧ᶜ_ = Graded.Context._∧ᶜ_
_·ᶜ_ = Graded.Context._·ᶜ_
_≤ᶜ_ = Graded.Context._≤ᶜ_

-- The lifted order relation is a partial order.

≤ᶜ-partial-order = Graded.Context.Properties.PartialOrder.≤ᶜ-poset

-- The zero grade context.
--
-- In the formalization and in this file, this context is denoted 𝟘ᶜ.

𝟘ᶜ = Graded.Context.𝟘ᶜ

-- The variable grade context.
--
-- This context is defined as the zero context with entry i updated to
-- grade one.

𝕖ᵢ = Graded.Context._,_≔_

------------------------------------------------------------------------
-- 2.4: Two-Sided Grade Typing

-- The one-sided grade typing relation.
--
-- In the formalization we do not define the one- and two-sided grade
-- typing separately. The one-sided grade typing is a special case of
-- the two-sided one when mode can only take one value as explained in
-- Section 3. When the definition in the formalization is instantiated
-- with such modes, one gets essentially the same definition as in the
-- paper, though with some additional multiplications by the unit grade.
--
-- Like the syntax and typing judgements, grade typing is defined
-- for the whole language, including those terms which are not covered
-- by this section or the paper.
--
-- In the formalization, this relation is referred to as "the usage
-- relation" and terms that are in the relation are said to be
-- "well-resourced".

_▸_ = Graded.Usage._▸[_]_

-- The two-sided grade typing relation for information flow.
--
-- Similarly to the one-sided grade typing we do not define two-sided
-- grade typing separately for information flow. This definition should
-- instead be seen as an instance of the general grade typing we define
-- in Section 3 using the lattice of modes from Example 8.
--
-- Like the syntax and typing judgements, grade typing is defined
-- for the whole language, including those terms which are not covered
-- by this section or the paper.
--
-- In the formalization, this relation is referred to as "the usage
-- relation" and terms that are in the relation are said to be
-- "well-resourced".
--
-- In the formalization, the mode argument is written as a superscript
-- while it is written in brackets in the code.

_▸[_]′_ = Graded.Usage._▸[_]_

-- The rule for fst is different from how it is presented in the paper,
-- but for the mode monoid with a bounded distributive lattice they
-- are equivalent.

fst-side-condition-⇔₁ =
  Graded.Modality.Instances.Bounded-distributive-lattice.Usage.fst-side-condition-⇔

-- An alternative grade typing rule for applications is admissible.

∘ₘ′ = Graded.Modality.Instances.Bounded-distributive-lattice.Usage.∘ₘ′

-- The two-sided grade typing relation for quantities.
--
-- Similarly to the one-sided grade typing we do not define two-sided
-- grade typing separately for quantities. This definition should
-- instead be seen as an instance of the general grade typing we define
-- in Section 3 using the modes from Example 7. In the paper, we
-- informally treat grades and modes the same in this part of the paper
-- meaning that some details like translation between modes and grades
-- are not shown.
--
-- Like the syntax and typing judgements, grade typing is defined
-- for the whole language, including those terms which are not covered
-- by this section or the paper.
--
-- In the formalization, this relation is referred to as "the usage
-- relation" and terms that are in the relation are said to be
-- "well-resourced".
--
-- In the formalization, the mode argument is written as a superscript
-- while it is written in brackets in the code.

_▸[_]″_ = Graded.Usage._▸[_]_

-- The rule for fst is different from how it is presented in the paper,
-- but for the mode monoid for quantitative applications they are
-- equivalent.

fst-side-condition-⇔₂ = Graded.Usage.Properties.Zero-one.fst-alt-mp-cond

-- A form of multiplication between modes and grades.
--
-- The formalization does not define the operations used in Figure 5 in
-- quite the same way as in the paper. Rather, the formalization uses
-- the mode monoid defined in Example 7.

_⊙_ = Graded.Mode.Instances.Zero-one._ᵐ·_

------------------------------------------------------------------------
-- 3: Unified Two-Sided Grade Typing

------------------------------------------------------------------------
-- 3.1: Monoids of Modes

-- Definition 5: Mode Monoids.

-- Throughout the formalization, the term "mode structure" is used for
-- what we call a "mode monoid" in the paper.
--
-- The notation used is different from the paper. In the formalization
-- and this file, the translation function to modes is denoted ⌞_⌟, the
-- translation function to grades is denoted ⌜_⌝, the mode
-- multiplication operator is denoted _·ᵐ_ and the unit and zero modes
-- are denoted 𝟙ᵐ and 𝟘ᵐ.

Mode-monoid = Graded.Mode.IsMode

-- The partial order relation for modes.

_≤ᵐ_ = Graded.Mode.IsMode._≤ᵐ_

-- The order is a partial order.

≤ᵐ-partial-order = Graded.Mode.IsMode.≤ᵐ-poset

-- Translation properties of the unit and zero modes and grades

⌞𝟙⌟≡𝟙ᵐ = Graded.Mode.IsMode.⌞𝟙⌟
⌞𝟘⌟≡𝟘ᵐ = Graded.Mode.IsMode.⌞𝟘⌟
⌜𝟙ᵐ⌝≡𝟙 = Graded.Mode.IsMode.⌜𝟙ᵐ⌝

-- If 𝟙ᵐ ≡ 𝟘ᵐ then all modes are equal.

≡-trivialᵐ = Graded.Mode.IsMode.≡-trivialᵐ

-- 𝟙ᵐ and 𝟘ᵐ are the least and greatest modes.

𝟙ᵐ≤ = Graded.Mode.IsMode.𝟙ᵐ≤
≤𝟘ᵐ = Graded.Mode.IsMode.≤𝟘ᵐ

-- Example 6: Trivial Mode Monoid.

trivialModeMonoid = Graded.Mode.Instances.Trivial.trivial

-- Example 7: Modes for Quantitative Grade Semirings

quantitativeModeMonoid = Graded.Mode.Instances.Zero-one.Zero-one-isMode

-- This mode monoid is defined together with the trivial one. The
-- definition takes a boolean argument for determining of two or one
-- modes should be allowed. In the former case, the grade semiring is
-- required to satisfy some additional properties as described in the
-- paper.

-- The properties required of the grade semiring is referred to in the
-- formalization as the semiring have a "well-behaved zero".

Well-behaved-zero = Graded.Modality.Has-well-behaved-zero

-- In the formalization, we only require that p is zero if p + q or
-- p ∧ q is zero. It follows that q is also zero from commutativity of
-- the operators.

+-positiveʳ =
  Graded.Modality.Properties.Has-well-behaved-zero.+-positiveʳ
∧-positiveʳ =
  Graded.Modality.Properties.Has-well-behaved-zero.∧-positiveʳ

-- The quantitative example grade semirings in Example 3 have a
-- well-behaved zero.

erasureHasWellBehavedZero =
  Graded.Modality.Instances.Erasure.Modality.erasure-has-well-behaved-zero

affineTypesHasWellBehavedZero =
  Graded.Modality.Instances.Affine.affine-has-well-behaved-zero

linearityHasWellBehavedZero =
    Graded.Modality.Instances.Linearity.linearity-has-well-behaved-zero

natHasWellBehavedZero =
  Graded.Modality.Instances.Nat.Nat-has-well-behaved-zero

-- Example 8: Modes for Security Lattices

latticeModeMonoid =
  Graded.Mode.Instances.Bounded-distributive-lattice.bounded-distributive-lattice-isMode

-- The general two-sided grade typing relation.
--
-- Like the syntax and typing judgements, grade typing is defined
-- for the whole language, including those terms which are not covered
-- by this section or the paper.
--
-- In the formalization, this relation is referred to as "the usage
-- relation" and terms that are in the relation are said to be
-- "well-resourced".
--
-- In the formalization, the mode argument is written as a superscript
-- while it is written in brackets in the code.

_▸[_]_ = Graded.Usage._▸[_]_

-- The side condition used for fst is equivalent to the ones used for
-- the specialized grade typing relations (when instantiated with
-- suitable mode monoids).

fst-side-condition-⇔₁′ =
  Graded.Modality.Instances.Bounded-distributive-lattice.Usage.fst-side-condition-⇔
fst-side-condition-⇔₂′ = Graded.Usage.Properties.Zero-one.fst-alt-mp-cond

------------------------------------------------------------------------
-- 3.2: Meta-Theory of Two-Sided Grade Typing

-- Theorem 9: Mode subsumption.

modeSubsumption = Graded.Usage.Properties.▸-≤ᵐ

-- Theorem 10: Mode inversion for grade typing.

modeInversion = Graded.Usage.Properties.▸ᵐ

-- Under mode 𝟘ᵐ, contexts are bounded by 𝟘ᶜ.

▸-𝟘ᵐ = Graded.Usage.Properties.▸-𝟘ᵐ

-- One of the axioms of modes lifted to contexts.

≤ᶜ⌜⌝·ᶜ = Graded.Mode.IsMode.≤ᶜ⌜⌝·ᶜ

-- Substitutions
--
-- Substitutions are indexed by two natural numbers. One represents the
-- number of variables in scope before the substitution is applied and
-- the other represents the number of variables in scope after.
--
-- Substitutions are represented as functions from de Bruijn indices
-- (i.e. Fin n) to Terms.

Subst = Definition.Untyped.Subst

-- Applying a substitution to a term.

_[_] = Definition.Untyped._[_]

-- Grade matrices.
--
-- Similarly to substitutions, matrices are indexed by two natural
-- numbers. Here, they also correspond to the size of the matrix.

gradeMatrix = Graded.Substitution.Substₘ

-- Vector/matrix multiplication.

_<*_ = Graded.Substitution._<*_

-- Mode vectors
--
-- In the formalization, mode vectors are represented as functions from
-- de Bruijn indices to modes. The lookup operation we use in the paper
-- is thus just function application in the formalization.

modeVector = Graded.Mode.Mode-vector

-- Definition 11: Grade Typing for Substitutions
--
-- In the paper, this definition uses the context 𝕖ᵢ multiplied by a
-- mode m. In the formalization the context used is the vector that is
-- zero everywhere but ⌜ m ⌝ for index i. These are the same up to
-- multiplication by 𝟘/𝟙.
--
-- In the formalization, the mode vector argument is written as a
-- superscript while it is written in brackets in the code.

_▶[_]_ = Graded.Substitution._▶[_]_

-- Translation of a grade context to a mode vector.

⌞_⌟ᶜ = Graded.Mode.IsMode.⌞_⌟ᶜ

-- Theorem 12: Admissibility of Substitution

substitutionAdmissible = Graded.Substitution.Properties.substₘ-lemma

-- A subsumption property for substitutions.

▶-≤ = Graded.Substitution.Properties.▶-≤

-- Corollary 13: Substitution of a single term.

sgSubstitutionAdmissible =
  Graded.Substitution.Properties.sgSubstₘ-lemma₂

-- Theorem 14: Subject reduction for Grade Typing.

subjectReduction = Graded.Reduction.usagePresTerm

------------------------------------------------------------------------
-- 4: Case Study: Combining Quantities and Security

-- Proposition 16: Products of Grade Semirings

productGradeSemiring =
  Graded.Modality.Instances.Product.Product-modality

-- Proposition 17: Products of Mode Monoids

productModeMonoid = Graded.Mode.Instances.Product.Product-isMode

-- Machine states
--
-- Machine states are parametrized by three natural numbers. One
-- corresponds to the size of the heap, one to the number of free
-- variables of the head (these two ensure that the weakening contains
-- translations from variable indices to pointer indices). The last
-- index represents the number of dummy entries in the heap (see below).

State = Graded.Heap.Untyped.State

-- Heaps
--
-- The type of heaps is indexed by two natural numbers. The first is the
-- size of the heap (the total number of entries) and is used to ensure
-- well-scopedness (that is, ensuring that pointers have a corresponding
-- entry). The second index represents the number of dummy indices the
-- heap contains. These are used when running open programs with erased
-- free variables but are not discussed in the paper. In this paper we
-- only consider the case when this is zero.

Heap = Graded.Heap.Untyped.Heap

-- Heap entries
--
-- The type of heap entries is indexed by two natural numbers which
-- denote the size of the heap in which the entry lives and the number
-- of free variables of its term.

Entry = Graded.Heap.Untyped.Entry

-- Pointers
--
-- Pointers are de Bruijn indices and are represented in the same way
-- as variables.

Ptr = Tools.Fin.Fin

-- Environments
--
-- Environments are represented as weakenings (renaming the variable
-- indices to pointer indices).

Env = Definition.Untyped.NotParametrised.Wk

-- Continuations
--
-- Continuations are indexed by one natural number, representing the
-- size of the heap to which it is associated. Again, this is used to
-- achieve well-scopedness.
--
-- The formalization contains additional continuations compared to the
-- paper, corresponding to parts of the language which are excluded from
-- the paper.

Continuation = Graded.Heap.Untyped.Cont

-- Stacks
--
-- Stacks are indexed in the same way as continuations. Stacks are
-- essentially lists of continuations.

Stack = Graded.Heap.Untyped.Stack

-- State transition relation
--
-- For technical reasons, different parts of the relation is defined
-- separately. The following is the union of all parts.

_⇾_ = Graded.Heap.Reduction._⇾_

-- Heap lookups
--
-- In the formalization, a more general definition is used which allows
-- looking up "several copies" at once or "at a different security
-- level" than the user's. For the full language this is necessary as
-- the grade used for lookups can change depending on the contents of
-- the stack but for the fragment we consider in the paper lookups will
-- always be for the grade (ℓ₀, 𝟙).

_⊢_↦_⨾_ = Graded.Heap.Untyped._⊢_↦[_]_⨾_

-- The definition in the formalization is different from the one used
-- in the paper but for the grade semiring and mode monoid we consider
-- they are equivalent.

↦-here-⇔ = Graded.Heap.Product.↦-here-⇔

-- The subtraction relation.

_-_≡_ = Graded.Modality.Properties.Subtraction._-_≡_

-- Subtraction from 𝟘 is only possible by 𝟘.
--
-- This property is proven under the assumption that the grade semiring
-- has a well-behaved zero. This is the case for the quantitative
-- example semirings we discuss in the paper (see above).

𝟘-p≡q = Graded.Modality.Properties.Subtraction.𝟘-p≡q

-- Subtraction for the quantitative example semirings in Example 3.
--
-- To help illustrate that subtraction is defined as in the paper we
-- include here alternative subtraction relations (for each instance)
-- from which it is clearer for which grades subtraction is defined and
-- what the result is. These relations are proved to be equivalent to
-- the proper subtraction relation.

-- Erasure

erasure-subtraction-def =
  Graded.Modality.Instances.Erasure.Properties._-_≡′_
erasure-subtraction-def-correct =
  Graded.Modality.Instances.Erasure.Properties.-≡↔-≡′

-- Affine types

affine-subtraction-def =
  Graded.Modality.Instances.Zero-one-many._-_≡′_
affine-subtraction-def-correct =
  Graded.Modality.Instances.Zero-one-many.-≡↔-≡′

-- Linear types

linearity-subtraction-def =
  Graded.Modality.Instances.Zero-one-many._-_≡′_
linearity-subtraction-def-correct =
  Graded.Modality.Instances.Zero-one-many.-≡↔-≡′

-- Nat

nat-subtraction-def =
  Graded.Modality.Instances.Nat._-_≡′_
nat-subtraction-def-correct =
  Graded.Modality.Instances.Nat.-≡↔-≡′

-- Theorem 17: Combined resource correctness and non-interference
--
-- The theorem in the paper states that the heaps should have well-typed
-- entries. In the formalization this is expressed using a typing
-- judgement for heaps that is not discussed in the paper.
--
-- The assumption that the grades of the heaps are given by γ[ρ] is
-- expressed using a grade typing relation for heaps.
--
-- In the paper there is an environment ρ for mapping variable names to
-- pointer names. In the formalized statement this is the identity
-- weakening since the heaps contain one entry for each variable in
-- scope.

soundness+non-interference =
  Graded.Heap.Product.soundness+non-interference

-- The theorem statement in the formalization includes the assumption
-- that there are no "secret matches". This refers to preventing pattern
-- matching on secret data but is not relevant for the fragment we
-- consider in the paper.

secret-matches = Graded.Heap.Product.no-secret-matches

-- ℓ₀-indistinguishabilitly of heaps is expressed using an auxiliary
-- definition

_~⟨⟩_ = Graded.Heap.Product._~⟨_⟩_

-- The property that all entries have quantities bounded by 𝟘 is
-- expressed using an auxiliary definition.

_≤ʰ_ = Graded.Heap.Product._≤ʰ_

------------------------------------------------------------------------
-- 5: Alternative Design Choices

------------------------------------------------------------------------
-- 5.3: Unsupported Modes

-- Using the affine or linear types grade semirings as mode monoids is
-- not supported.

¬Affine/Linear-modeMonoid =
  Graded.Mode.Instances.Zero-one-many.¬Zero-one-many-isMode

-- 𝟙ᵐ is the least mode

𝟙ᵐ≤′ = Graded.Mode.IsMode.𝟙ᵐ≤

-- For the linear and affine types grade semirings, ω is the least
-- grade.

ω≤′ = Graded.Modality.Instances.Zero-one-many.ω≤
