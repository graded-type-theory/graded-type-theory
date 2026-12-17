------------------------------------------------------------------------
-- Code related to the paper "A graded modal dependent type theory with
-- erasure, formalized" by Andreas Abel, Nils Anders Danielsson and
-- Oskar Eriksson.
------------------------------------------------------------------------

-- Note that Naïm Camille Favier, Eve Geng, Gaëtan Gilbert, Ondřej
-- Kubánek, Wojciech Nawrocki, Joakim Öhman and Andrea Vezzosi have
-- also contributed to the code, and some changes to the code were
-- made after feedback from anonymous reviewers.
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
import Configuration-types.Configuration.Zero-one
import Configuration-types.Natrec

import Definition.LogicalRelation.Simplified
import Definition.Typed
import Definition.Typed.Consequences.Admissible.Sigma
import Definition.Typed.Consequences.Canonicity
import Definition.Typed.Consequences.Reduction
import Definition.Typed.Decidable
import Definition.Typed.Decidable.Equality
import Definition.Typed.Eta-long-normal-form
import Definition.Typed.Inversion
import Definition.Typed.Properties
import Definition.Typed.Substitution
import Definition.Untyped
import Definition.Untyped.Empty
import Definition.Untyped.Nat
import Definition.Untyped.Sigma

import Graded.Context
import Graded.Context.Properties
import Graded.Derived.Empty
import Graded.Derived.Sigma
import Graded.Erasure.Consequences.Non-interference
import Graded.Erasure.Consequences.Soundness
import Graded.Erasure.Examples
import Graded.Erasure.Extraction
import Graded.Erasure.Extraction.Properties.Usage
import Graded.Erasure.LogicalRelation
import Graded.Erasure.LogicalRelation.Fundamental
import Graded.Erasure.LogicalRelation.Fundamental.Counterexample
import Graded.Erasure.LogicalRelation.Hidden
import Graded.Erasure.LogicalRelation.Reduction
import Graded.Erasure.SucRed
import Graded.Erasure.Target
import Graded.Erasure.Target.Non-terminating
import Graded.FullReduction
import Graded.Modality
import Graded.Modality.Instances.Affine
import Graded.Modality.Instances.Bounded-distributive-lattice
import Graded.Modality.Instances.Erasure.Modality
import Graded.Modality.Instances.Erasure.Properties
import Graded.Modality.Instances.Information-flow
import Graded.Modality.Instances.Linear-or-affine
import Graded.Modality.Instances.Linearity
import Graded.Modality.Instances.Linearity.Examples.Bad.Nr
import Graded.Modality.Instances.Unit
import Graded.Modality.Instances.Zero-one-many
import Graded.Modality.Properties.Addition
import Graded.Modality.Properties.Division
import Graded.Modality.Properties.Has-well-behaved-zero
import Graded.Modality.Properties.Multiplication
import Graded.Mode
import Graded.Mode.Instances.Zero-one
import Graded.Mode.Instances.Zero-one.Variant
import Graded.Reduction.Zero-one
import Graded.Substitution
import Graded.Substitution.Properties
import Graded.Usage
import Graded.Usage.Decidable
import Graded.Usage.Inversion
import Graded.Usage.Properties
import Graded.Usage.Properties.Has-well-behaved-zero
import Graded.Usage.Restrictions.Satisfied

------------------------------------------------------------------------
-- Differences between the paper and the code
------------------------------------------------------------------------

-- The code does not follow the paper exactly. Notably, the
-- formalisation contains parameters that make it possible to control
-- whether certain features should be included or not (in addition to
-- the possibility to choose what grade semiring to use):

-- * One can choose which modes the theory supports in the form of a
--   "mode structure" with respect to a given grade semiring.

Mode-structure = Graded.Mode.IsMode

-- In the paper the theory with either a single mode or two modes is
-- discussed.

Zero-one-mode  = Graded.Mode.Instances.Zero-one.Zero-one-isMode

-- In the formalization, the choice of allowing one or two modes is done
-- through the type Mode-variant.

Mode-variant = Graded.Mode.Instances.Zero-one.Variant.Mode-variant

-- * One can choose whether to allow strong unit types. Furthermore
--   one can choose whether to allow binders of the form B_p^q, where
--   p and q are grades and B is "Π", "strong Σ" or "weak Σ":

types = Configuration-types.Type-configuration

--   This parameter does not affect the syntax, but if a term has a
--   certain type ("Unit" or "B_p^q C D"), then this type must be
--   allowed:

Unit-allowed = Definition.Typed.Inversion.⊢∷Unit→Unit-allowed
ΠΣ-allowed   = Definition.Typed.Inversion.⊢∷ΠΣ→ΠΣ-allowed

-- * One can choose whether to allow the term prodrec_r,p^q (and one
--   can choose to only allow this term for the mode 𝟘ᵐ):

prodrec = Configuration-types.Configuration.Prodrec-allowed

--   This only affects the usage relation. If prodrec_r,p^q A t u is
--   well-resourced (with respect to a given mode), then the term is
--   allowed (for that mode):

prodrec-allowed = Graded.Usage.Inversion.inv-usage-prodrec

--   One can use this parameter to rule out erased matches for weak
--   Σ-types:

no-erased-matches =
  Configuration-types.Configuration.Zero-one.no-erased-matches

-- * One can choose which usage rule to use for natrec, either
--   using the one defined using natrec-star, or the alternative
--   usage rule from Section 7.1.4 (as mentioned above, a third usage
--   rule has been added since the paper was published).
--
--   Mutually exclusive types, Nr-available, Nr-not-available
--   are used to control which usage rules are available for natrec.
--   If Nr-available is inhabited then the rule with the nr function is
--   used and if Nr-not-available is inhabited then the rule from
--   Section 7.1.4 is used. (There is also a third option which is not
--   presented here.)

Nr-available =
  Configuration-types.Configuration.Nr-available
Nr-not-available =
  Configuration-types.Configuration.Nr-not-available

-- Note that some results have only been proved for certain variants
-- of the theory.

-- Some modules are parameterized by a collection of equality
-- relations and properties of those relations. The reducibility
-- logical relation and its fundamental lemmas are defined/proved for
-- any such collection, and can be instantiated for either the normal
-- type and term equality, or algorithmic equality relations.

-- The formalized type theory is larger than the one presented in the
-- paper and additionally contains:
--
-- * Identity types. One can optionally enable equality reflection, and
--   some properties have been proved under the assumption that equality
--   reflection is not enabled (in some cases the assumption is that
--   equality reflection is not enabled or the context is empty).
--
-- * Instead of a single universe there is a countably infinite universe
--   hierarchy, with optional support for a level type and universe
--   polymorphism, and optional support for the levels ω, ω + 1, and so
--   on.
--
-- * Quotient types.
--
-- * Top-level definitions with optional support for opacity.
--
-- Generally, the results we present in the paper hold also when these
-- features are included but some results might only have been shown
-- with some of these features turned off or with changed preconditions.
-- The most notable is perhaps that soundness of erasure is shown under
-- the assumption that we do not have equality reflection.

-- There are also other differences between the paper and the
-- formalisation. Quite a few such differences are noted below.

------------------------------------------------------------------------
-- Pointers to results from the paper
------------------------------------------------------------------------

-- The remainder of this file contains pointers to results from the
-- paper.

------------------------------------------------------------------------
-- 2: Relation to the state of the art

------------------------------------------------------------------------
-- 2.2: Usage accounting also in types

-- A relation which can be used to force the two grade annotations on
-- Π- and Σ-types to be equal.

ΠΣ-allowed′ = Configuration-types.Type-configuration.ΠΣ-allowed

------------------------------------------------------------------------
-- 3: Grades as ordered semirings

-- Definition 3.1: Grade semiring.
--
-- Unlike in the paper equality is not required to be decidable (only
-- equality with the grade 𝟘). Instead this property is assumed where
-- it is used.
--
-- In the formaliztion, grade semiring are defined without nr functions.
-- Instead, grade semiring may satisfy the property of "having an nr
-- function". In the paper we assume that all grade semirings have an nr
-- function.
--
-- In the formalization, grade semirings are referred to as
-- "modalities".

Grade-semiring = Graded.Modality.Modality
Has-nr = Graded.Modality.Has-nr

-- Addition and multiplication are monotone operations.

+-monotone = Graded.Modality.Properties.Addition.+-monotone
·-monotone = Graded.Modality.Properties.Multiplication.·-monotone

-- Usage contexts.
--
-- The usage contexts are defined as (length-indexed) lists, not as
-- functions from variables.

Conₘ = Graded.Context.Conₘ

-- Lifted operators for usage contexts.

_+_ = Graded.Context._+ᶜ_
_·_ = Graded.Context._·ᶜ_
_∧_ = Graded.Context._∧ᶜ_
nrᶜ = Graded.Context.nrᶜ

-- Usage contexts of a given size form a left semimodule.

left-semimodule = Graded.Context.Properties.Conₘ-semimodule

-- The order relation lifted to usage contexts.

_≤_ = Graded.Context._≤ᶜ_

-- The trivial (one element) grade semiring.

unitGradeSemiring = Graded.Modality.Instances.Unit.UnitModality

-- The erasure grade semiring.

erasureGradeSemiring =
  Graded.Modality.Instances.Erasure.Modality.ErasureModality

-- The erasure grade semiring has only one lawful definition of the nr
-- function.

erasure-nr-unique =
  Graded.Modality.Instances.Erasure.Properties.nr-unique

-- An "affine types" grade semiring.

affineGradeSemiring =
  Graded.Modality.Instances.Affine.affineModality

-- A "linear types" grade semiring.

linearityGradeSemiring =
  Graded.Modality.Instances.Linearity.linearityModality

-- A "linear or affine types" grade semiring.
--
-- Note that the names of two of the grades differ from those used in
-- the paper. The formalization uses ≤ω for unrestricted usage and ≤𝟙
-- for affine usage.

linearOrAffineGradeSemiring =
  Graded.Modality.Instances.Linear-or-affine.linear-or-affine

-- Bounded, distributive lattices are grade semirings.

boundedDistributiveLatticeGradeSemiring =
  Graded.Modality.Instances.Bounded-distributive-lattice.modality

-- A valid nr function for bounded, distributive lattices.

boundedDistributiveLatticeGradeSemiring-nr =
  Graded.Modality.Instances.Bounded-distributive-lattice.nr≡∧

------------------------------------------------------------------------
-- 4: Type Theory with Grades

-- The grammar of the language.
--
-- As discussed above, the grammar contains more terms than are
-- included in the paper related to e.g. identity types, definitions and
-- quotient types. It also contains unit types which are only discussed
-- in Section 7.3.
--
-- Unlike in the paper the type of weakenings is well-scoped: it is
-- indexed by a natural number, the numer of free variables it may refer
-- to (or the size of the context under which it is typed).

grammar = Definition.Untyped.Term

-- Weakenings.
--
-- Unlike in the paper the type of weakenings is well-scoped: it is
-- indexed by two natural numbers, the sizes of the target and source
-- contexts, respectively.
--
-- The lifting constructor ⇑ is called lift, and the shifting
-- constructor ↑ is called step.

Wk = Definition.Untyped.Wk

-- Application of a weakening to a term.
--
-- Note that the notation used for applying a weakening is different
-- in the paper and the formalization.

weakening = Definition.Untyped.wk

-- Application of a weakening to a de Bruijn index.

weakening-of-variable = Definition.Untyped.wkVar

-- Substitutions.
--
-- Unlike in the paper the type of substitutions is well-scoped: it is
-- indexed by two natural numbers, the sizes of the target and source
-- contexts, respectively.

Subst = Definition.Untyped.Subst

-- Application of a substitution to a term.

_[_] = Definition.Untyped._[_]

-- Some other substitution operations from the paper.

identity  = Definition.Untyped.idSubst
shifting  = Definition.Untyped.wk1Subst
lifting   = Definition.Untyped.liftSubst
extension = Definition.Untyped.consSubst
head      = Definition.Untyped.head
tail      = Definition.Untyped.tail

-- The typing relations.
--
-- These relations are parametrised by a value of type
-- Type-configuration, which can be used to restrict certain types, as
-- discussed above.
--
-- Note also that some rules for Π and Σ have been merged.
--
-- In some rules fording (equality hypotheses) is used to equate
-- grades. In the paper such equated grades are simply shown as a
-- single grade.

⊢_      = Definition.Typed.⊢_
_⊢_     = Definition.Typed._⊢_
_⊢_∷_   = Definition.Typed._⊢_∷_
_⊢_≡_   = Definition.Typed._⊢_≡_
_⊢_≡_∷_ = Definition.Typed._⊢_≡_∷_
_∷_∈_   = Definition.Typed._∷_∈_

-- Typing contexts.

Con = Definition.Untyped.Con

-- One can define something like prodrec for the strong Σ-types.

prodrec-for-Σₚ              = Definition.Untyped.Sigma.prodrecˢ
prodrec-for-Σₚ-type-correct = Definition.Typed.Properties.prodrecˢⱼ

-- However, our definition does not in general satisfy the usage rule
-- for prodrec.

prodrec-for-Σₚ-usage = Graded.Derived.Sigma.¬prodrecₘ

-- One can also define projections for weak Σ-types by using prodrec.

fst-for-Σᵣ = Definition.Untyped.Sigma.Fstʷ-sndʷ.fstʷ
snd-for-Σᵣ = Definition.Untyped.Sigma.Fstʷ-sndʷ.sndʷ

-- However, η-equality does not hold in general for our definitions.

no-η-equality-Σᵣ =
  Definition.Typed.Consequences.Admissible.Sigma.¬-Σʷ-η-prodʷ-fstʷ-sndʷ

-- Reduction relations

_⊢_⇒_    = Definition.Typed._⊢_⇒_
_⊢_⇒_∷_  = Definition.Typed._⊢_⇒_∷_
_⊢_⇒*_   = Definition.Typed._⊢_⇒*_
_⊢_⇒*_∷_ = Definition.Typed._⊢_⇒*_∷_

-- Theorem 4.1: WHNF:s do not reduce.

Theorem-4-1a = Definition.Typed.Properties.whnfRed*Term
Theorem-4-1b = Definition.Typed.Properties.whnfRed*

-- Theorem 4.2: WHNF is unique.

Theorem-4-2a = Definition.Typed.Properties.whrDet*Term
Theorem-4-2b = Definition.Typed.Properties.whrDet*

-- Some properties that are proved via well-founded induction or a
-- reducibility logical relation:

-- * Admissibility of substitution.

substitutionAdmissible =
  Definition.Typed.Substitution.subst-⊢
substitutionAdmissibleEq =
  Definition.Typed.Substitution.subst-⊢≡

-- * Normalization.

normalization     = Definition.Typed.Consequences.Reduction.whNorm
normalizationTerm = Definition.Typed.Consequences.Reduction.whNormTerm

-- * Decidability of equality.

decEq     = Definition.Typed.Decidable.Equality.decEq
decEqTerm = Definition.Typed.Decidable.Equality.decEqTerm

-- * Decidability of type-checking for some terms and types.

decTypeCheck      = Definition.Typed.Decidable.decConTermTypeᶜ
decTypeCheck′     = Definition.Typed.Decidable.decTermᶜ
decTypeCheckType  = Definition.Typed.Decidable.decConTypeᶜ
decTypeCheckType′ = Definition.Typed.Decidable.dec

------------------------------------------------------------------------
-- 5: Assigning grades

-- Definition 5.1: The usage relation.
--
-- The usage relation is indexed by a mode, and one can choose to have
-- only one mode (𝟙ᵐ). In this case the mode 𝟘ᵐ is equal to 𝟙ᵐ,
-- m ᵐ· p is equal to 𝟙ᵐ, and ⌜ m ⌝ is equal to the grade semiring's
-- one.
--
-- The usage rules for prodrec and emptyrec in the paper contain
-- side conditions. In the formalization these are more general and
-- mention more grades as well as the mode.
--
-- There are three alternative usage rules for natrec. One is the one
-- from Section 5 using an nr funciton. There are also two rules which
-- are not used in this paper.

_▸_ = Graded.Usage._▸[_]_

-- A safe head function for lists

safe-head = Graded.Erasure.Examples.head

-- Definition 5.2: Usage inference.

∣_∣ = Graded.Usage.⌈_⌉

-- Theorem 5.1: Principality.

Theorem-5-1a = Graded.Usage.Properties.usage-inf
Theorem-5-1b = Graded.Usage.Properties.usage-upper-bound

-- Theorem 5.2: Decidability of the usage relation.

Theorem-5-2a = Graded.Usage.Decidable.⌈⌉▸[_]?′_
Theorem-5-2b = Graded.Usage.Decidable._▸[_]?_

-- Substitution matrices.

subst-matrix = Graded.Substitution.Substₘ

-- Multiplication of usage contexts and substitution matrices.

_<*_ = Graded.Substitution._<*_

-- Definition 5.3.
--
-- Compared to the paper, this predicate has been generalised to
-- account for modes.

_▶_ = Graded.Substitution._▶[_]_

-- Theorem 5.3: Substitution.

Theorem-5-3 = Graded.Substitution.Properties.substₘ-lemma₁

-- The previous theorem is restricted to a setting with only one mode.
-- There is also a more general substitution lemma.

main-substitution-lemma = Graded.Substitution.Properties.substₘ-lemma

-- Theorem 5.4: Subject reduction.

Theorem-5-4 = Graded.Reduction.Zero-one.usagePresTerm₀₁

-- Definition 5.4: Substitution matrix inference.

∥_∥ = Graded.Substitution.∥_∥

-- Theorem 5.5: Principality.

Theorem-5-5 = Graded.Substitution.Properties.subst-calc-correct′

------------------------------------------------------------------------
-- 6: Erasure Case Study

-- Definition 6.1: Well-behaved zero.

Has-well-behaved-zero = Graded.Modality.Has-well-behaved-zero

-- If the grade semiring has a well-behaved zero then zero is maximal.

𝟘-maximal = Graded.Modality.Properties.Has-well-behaved-zero.𝟘≮

-- Four grade semiring instances from the paper have well-behaved zeros.

erasure-has-well-behaved-zero =
  Graded.Modality.Instances.Erasure.Modality.erasure-has-well-behaved-zero
linearity-has-well-behaved-zero =
  Graded.Modality.Instances.Linearity.linearity-has-well-behaved-zero
affine-has-well-behaved-zero =
  Graded.Modality.Instances.Affine.affine-has-well-behaved-zero
linear-or-affine-has-well-behaved-zero =
  Graded.Modality.Instances.Linear-or-affine.linear-or-affine-has-well-behaved-zero

-- The trivial modality does not have a well-behaved zero.

unit-does-not-have-well-behaved-zero =
  Graded.Modality.Instances.Unit.¬unit-has-well-behaved-zero

-- Theorem 6.1: Variable usage.

Theorem-6-1 =
  Graded.Usage.Properties.Has-well-behaved-zero.valid-var-usage

-- An example: The polymorphic identity function. (The paper uses the
-- function "λ⁰λ^ωx₀", but in the formalization it takes an additional
-- argument which is intended to be the universe level of the type
-- argument.)

id = Graded.Erasure.Examples.id

-- The identity function is well-typed.

⊢id = Graded.Erasure.Examples.⊢id

-- The identity function is well-resourced.

▸id = Graded.Erasure.Examples.▸id

-- The identity function applied to three free variables.

id-generic = Graded.Erasure.Examples.id-generic

-- The term id-generic is well-typed.

⊢id-generic = Graded.Erasure.Examples.⊢id-generic

-- The term id-generic is well-resourced.

▸id-generic = Graded.Erasure.Examples.▸id-generic

-- The grammar of the untyped target language.
--
-- The syntax is well-scoped.

target = Graded.Erasure.Target.Term

-- The reduction relation of the target language.
--
-- In the formalization we only define one reduction relation but
-- application are annotated to either be "strict" or "non-strict". Some
-- reduction rules vary depending on this annotation.

_⇒_  = Graded.Erasure.Target._⊢_⇒_
_⇒*_ = Graded.Erasure.Target._⊢_⇒*_

-- Definition 6.2: Extraction.
--
-- The definition is actually the one given in Section 8.

_• = Graded.Erasure.Extraction.erase

-- The term loop.

loop = Graded.Erasure.Target.Non-terminating.loop

-- Reduction of loop does not terminate.

loop-reduces-forever =
  Graded.Erasure.Target.Non-terminating.loop-reduces-forever

-- An example: The identity function applied to ℕ and zero.

id-ℕ-zero = Graded.Erasure.Examples.id-ℕ-zero

-- The term id-ℕ-zero is well-typed.

⊢id-ℕ-zero = Graded.Erasure.Examples.⊢id-ℕ-zero

-- The term id-ℕ-zero is well-resourced.

▸id-ℕ-zero = Graded.Erasure.Examples.▸id-ℕ-zero

-- In the non-strict semantics, one of the arguments and the lambda
-- gets erased by the extraction function.

erase-non-strict-id-ℕ-zero =
  Graded.Erasure.Examples.erase-non-strict-id-ℕ-zero

-- In the strict semantics, one of the arguments gets erased by the
-- extraction function but both lambdas are preserved.

erase-strict-id-ℕ-zero =
  Graded.Erasure.Examples.erase-strict-id-ℕ-zero

-- It is not safe to remove all erased lambdas in the strict semantics.

not-safe-to-remove-lambdas =
  Graded.Erasure.Consequences.Soundness.no-run-time-canonicity-if-strict-and-arguments-removed

-- Theorem 6.2: Erasure is complete.

Theorem-6-2 = Graded.Erasure.Extraction.Properties.Usage.erased-hasX

-- The term id-ℕ-zero reduces to zero.

id-ℕ-zero⇒*zero = Graded.Erasure.Examples.id-ℕ-zero⇒*zero

-- The erasure of id-ℕ-zero reduces to zero.

erase-id-ℕ-zero⇒*zero = Graded.Erasure.Examples.erase-id-ℕ-zero⇒*zero

-- The empty context is consitent.

consistent = Definition.Typed.Consequences.Canonicity.¬Empty

-- Definition 6.3: The logical relation for types.

_⊨_ = Definition.LogicalRelation.Simplified._⊨_

-- Theorem 6.3: Type reducibility.

Theorem-6-3 = Definition.LogicalRelation.Simplified.⊢→⊨

-- Definition 6.5: Erasure logical relation.
--
-- For Σ-types the presentation is different from that in the paper to
-- account for the possibility to erase the first component, which is
-- added in Section 8. For the language treated in Section 6 one can
-- restrict attention to Σ-types of the form Σ_k,1^q A B.
--
-- In the paper we fix a well-formed, consistent context Δ₀. In the
-- formalization this is partly implemented through module parameters.

_®_∷_/_ = Graded.Erasure.LogicalRelation._®_∷_/_

-- The logical relation for natural numbers.
--
-- In the paper this is written with ℕ as a subscript.

_®ℕ_ = Graded.Erasure.LogicalRelation._®_∷ℕ

-- Well-typed substitutions.

_⊢ˢ_∷_ = Definition.Typed.Substitution._⊢ˢ_∷_

-- Definition 6.5: Substitution logical relation.
--
-- The current definition does not take the same arguments as the
-- definition in the paper: a mode has been added.

_®_∷[_]_◂_ = Graded.Erasure.LogicalRelation.Hidden._®_∷[_]_◂_

-- Definition 6.6: Validity.
--
-- The current definition does not take the same arguments as the
-- definition in the paper: a mode has been added.

_▸_⊩ʳ_∷[_]_ = Graded.Erasure.LogicalRelation.Hidden._▸_⊩ʳ_∷[_]_

-- Theorem 6.4: Closure under expansion.

Theorem-6-4 = Graded.Erasure.LogicalRelation.Reduction.redSubstTerm*

-- Theorem 6.5: Subsumption.

Theorem-6-5a =
  Graded.Erasure.LogicalRelation.Hidden.subsumption-®∷[∣]◂
Theorem-6-5b =
  Graded.Erasure.LogicalRelation.Hidden.subsumption-▸⊩ʳ∷[]

-- Theorem 6.6: Fundamental lemma.

fundamental =
  Graded.Erasure.LogicalRelation.Fundamental.Fundamental.fundamental

-- Theorem 6.7: Erased substitutions.

Theorem-6-7 = Graded.Erasure.LogicalRelation.Hidden.®∷[]◂𝟘ᶜ

-- Theorem 6.8: Logical erasure soundness

Theorem-6-8 =
  Graded.Erasure.LogicalRelation.Fundamental.Fundamental.fundamentalErased

-- Extended reduction relations.
--
-- Note that the extended relation for the target language is used in
-- the statement of soundness of extraction when terms are extracted
-- to terms with non-strict applications, but not when terms are
-- extracted to terms with strict applications.

_⊢_⇒ˢ_∷ℕ  = Graded.Erasure.SucRed._⊢_⇒ˢ_∷ℕ
_⊢_⇒ˢ*_∷ℕ = Graded.Erasure.SucRed._⊢_⇒ˢ*_∷ℕ
_⇒ˢ_      = Graded.Erasure.SucRed._⊢_⇒ˢ_
_⇒ˢ*_     = Graded.Erasure.SucRed._⊢_⇒ˢ*_

-- Theorem 6.9: Operational erasure soundness.
--
-- The assumption that erased matches are not allowed for weak Σ-types
-- (unless the context is empty) is expressed in a different way:
-- erased matches are actually allowed if 1 = 0. However, another
-- assumption is that the grade semiring has a well-behaved zero, which
-- implies that 1 ≠ 0.

soundness = Graded.Erasure.Consequences.Soundness.Soundness.soundness-ℕ

------------------------------------------------------------------------
-- 7: Discussion

------------------------------------------------------------------------
-- 7.1: Usage counting for the natural number eliminator

-- The erasure semiring has only one lawful definition of the nr
-- function.

erasure-nr-unique′ =
  Graded.Modality.Instances.Erasure.Properties.nr-unique

-- An nr function for the linearity grade semiring that does not capture
-- linearity.

linearity-bad-nr =
  Graded.Modality.Instances.Zero-one-many.zero-one-many-greatest-star-nr

-- Addition for natural numbers.

plus = Definition.Untyped.Nat.plus′

-- With the bad nr function, adding two different variables count both
-- as being used ω times.

▸plus′-x₀-x₁ =
  Graded.Modality.Instances.Linearity.Examples.Bad.Nr.▸plus′-x₀-x₁

-- With the bad nr function, adding a variables to itself counts it as
-- being used linearly.

▸plus′-x₀-x₀ =
  Graded.Modality.Instances.Linearity.Examples.Bad.Nr.▸plus′-x₀-x₀

-- The bad nr function is the greatest "natrec-star" operator.

nr-greatest-⊛ = Graded.Modality.Instances.Zero-one-many.⊛-greatest

-- An alternative usage rule for natrec does not support usage
-- inference.
--
-- The inference function defined in Definition 5.2 is defined under the
-- assumption that the property Natrec-mode-supports-usage-inference
-- holds. This property holds if the usage rule for natrec with nr
-- functions is used. If the one with lower bounds are used, the
-- grade semiring is required to satisfy an additional property.

no-inference-without-nr =
  Configuration-types.Natrec.Natrec-mode-supports-usage-inference

-- An nr function for the affine types semiring.

affine-nr = Graded.Modality.Instances.Zero-one-many.nr

-- An nr function for the linear types semiring.

linear-nr = Graded.Modality.Instances.Zero-one-many.nr

-- An nr function for the linear and affine types semiring.

linear-or-affine-nr = Graded.Modality.Instances.Linear-or-affine.nr

------------------------------------------------------------------------
-- 7.2: Erased matches

-- Theorem 7.1: Canonicity.
--
-- Instead of the assumption "erased matches are not allowed for weak
-- Σ-types" the theorem uses the assumption "either (the grade semiring
-- is non-trivial implies that erased matches are not allowed for weak
-- Σ-types, weak unit types, and identity types) or the context is
-- empty". However, note that another assumption is that the grade
-- semiring has a well-behaved zero, which implies that 1 ≠ 0.

Theorem-7-1 =
  Graded.Erasure.Consequences.Soundness.Soundness.soundness-ℕ-only-source

-- If (certain kinds of) erased matches are allowed for weak Σ-types,
-- and additionally some Σ-types are allowed, then there is a
-- counterexample to Theorem 7.1 without the assumption "erased
-- matches are not allowed unless the context is empty".

counterexample₁ =
  Graded.Erasure.Consequences.Soundness.soundness-ℕ-only-source-counterexample₁

-- The above counterexample is not a counterexample to canonicity for
-- the target language.

not-counterexample =
  Graded.Erasure.Consequences.Soundness.soundness-ℕ-only-target-not-counterexample₁

-- If (certain kinds of) erased matches are allowed for weak Σ-types,
-- and additionally some Σ-types are allowed, then one cannot prove a
-- variant of the fundamental lemma (Theorem 6.12) without the
-- assumption "erased matches are not allowed or the context is empty"
-- (assuming that Agda is consistent).

counterexample₂ =
  Graded.Erasure.LogicalRelation.Fundamental.Counterexample.negation-of-fundamental-lemma-with-erased-matches₁

------------------------------------------------------------------------
-- 7.3: Unit types


-- The typing rules and reduction relation extended with the two unit
-- types.

_⊢″_     = Definition.Typed._⊢_
_⊢″_∷_   = Definition.Typed._⊢_∷_
_⊢″_≡_   = Definition.Typed._⊢_≡_
_⊢″_≡_∷_ = Definition.Typed._⊢_≡_∷_
_⊢″_⇒_∷_ = Definition.Typed._⊢_⇒_∷_

-- The usage relation extended with the two unit types.

_▸′_ = Graded.Usage._▸[_]_

-- A variant of emptyrec

emptyrec-sink = Definition.Untyped.Empty.emptyrec-sink

-- A usage rule for emptyrec-sink.

▸emptyrec-sink = Graded.Derived.Empty.▸emptyrec-sink

-- A counterexample for erasure soundness in the presence of erased
-- matches for the weak unit type.

counterexample₃ =
  Graded.Erasure.Consequences.Soundness.soundness-ℕ-only-source-counterexample₅

------------------------------------------------------------------------
-- 7.4: Information flow interpretation

-- A non-interference result.

non-interference =
  Graded.Erasure.Consequences.Non-interference.non-interference

-- The identity function taking an H-labeled argument is not
-- well-resourced. Note that the grade H is named 𝟘 in the
-- formalization.

¬▸idᴴ = Graded.Modality.Instances.Erasure.Properties.¬▸id⁰

-- If division by q is supported, then p / q is the least r such that
-- p ≤ q · r, and _/ q is monotone.

/-least    = Graded.Modality.Properties.Division./-least-≤·
/-monotone = Graded.Modality.Properties.Division./-monotoneˡ′

-- The total order L ≤ M ≤ H.

L≤M≤H = Graded.Modality.Instances.Information-flow.L≤M≤H

-- Division laws.

/𝟙≡  = Graded.Modality.Properties.Division./𝟙≡′
/𝟘≡𝟙 = Graded.Modality.Properties.Division./𝟘≡𝟙′
/≡𝟙  = Graded.Modality.Properties.Division./≡𝟙′
𝟙/≡𝟙 = Graded.Modality.Properties.Division.𝟙/≡𝟙′
𝟘/≡𝟘 = Graded.Modality.Properties.Division.𝟘/≡𝟘′

------------------------------------------------------------------------
-- 8: Extension: Modes and Graded Σ-types

-- Modes.
--
-- The mode 1_M is denoted by 𝟙ᵐ. One can choose whether to allow or
-- disallow 0_M. If 0_M is allowed, then it is represented by
-- applications of the constructor 𝟘ᵐ: this constructor takes an
-- argument which indicates that 0_M is allowed.
--
-- Note that for the definitions and theorems in Section 8 a grade
-- semiring for which 0_M is allowed should be used.

Mode = Graded.Mode.Instances.Zero-one.Mode

-- Translating modes to grades.
--
-- In the paper this function is denoted by an overline.

⌜_⌝ = Graded.Mode.Instances.Zero-one.⌜_⌝

-- Translating grades to modes.
--
-- In the paper this function is denoted by an underline.

⌞_⌟ = Graded.Mode.Instances.Zero-one.⌞_⌟

-- Scaling modes by grades.

_⊙_ = Graded.Mode.Instances.Zero-one._ᵐ·_

-- The syntax, the type system, and the reduction relations.

grammar′  = Definition.Untyped.Term
⊢′_       = Definition.Typed.⊢_
_⊢′_      = Definition.Typed._⊢_
_⊢′_∷_    = Definition.Typed._⊢_∷_
_⊢′_≡_    = Definition.Typed._⊢_≡_
_⊢′_≡_∷_  = Definition.Typed._⊢_≡_∷_
_∷_∈′_    = Definition.Typed._∷_∈_
_⊢′_⇒_    = Definition.Typed._⊢_⇒_
_⊢′_⇒_∷_  = Definition.Typed._⊢_⇒_∷_
_⊢′_⇒*_   = Definition.Typed._⊢_⇒*_
_⊢′_⇒*_∷_ = Definition.Typed._⊢_⇒*_∷_

-- Definition 8.1: Moded grading.
--
-- In the paper the mode is written as a superscript instead of within
-- brackets.

_▸[_]_ = Graded.Usage._▸[_]_

-- A term t is well-resourced with respect to the zero usage context
-- and the zero mode exactly when all subterms of the form
-- prodrec_r,p^q A u v and emptyrec_p A u in t are allowed (and some
-- other conditions, related to term formers not discussed in the paper,
-- hold).

𝟘ᶜ▸[𝟘ᵐ]⇔ = Graded.Usage.Restrictions.Satisfied.𝟘ᶜ▸[𝟘ᵐ]⇔

-- Theorem 8.1: Moded subject reduction.

Theorem-8-1 = Graded.Reduction.Zero-one.usagePresTerm₀₁

-- The extraction function.

_•′ = Graded.Erasure.Extraction.erase

-- Theorem 8.2: Operational erasure soundness.
--
-- The assumption that erased matches are not allowed for weak Σ-types
-- (unless the context is empty) is expressed in a different way:
-- erased matches are actually allowed if 1 = 0. However, another
-- assumption is that the grade semiring has a well-behaved zero, which
-- implies that 1 ≠ 0.

Theorem-8-2 =
  Graded.Erasure.Consequences.Soundness.Soundness.soundness-ℕ

-- A definition of η-long normal forms.

_⊢nf_∷_ = Definition.Typed.Eta-long-normal-form._⊢nf_∷_

-- If "Π 𝟙 , r" and "Σₚ p , q" are allowed, then the identity function
-- lam 𝟙 (var x0) has type
-- Π 𝟙 , r ▷ Σₚ p , q ▷ ℕ ▹ ℕ ▹ Σₚ p , q ▷ ℕ ▹ ℕ, is well-resourced in
-- the empty context, and is definitionally equal to the η-long normal
-- form lam 𝟙 (prodₚ p (fst p (var x0)) (snd p (var x0))). However,
-- this η-long normal form is well-resourced in the empty context if
-- and only if either p is 𝟙, or p is 𝟘, 𝟘ᵐ is allowed, and 𝟙 ≤ 𝟘.

η-long-nf-for-id⇔≡𝟙⊎≡𝟘 =
  Graded.Reduction.Zero-one.η-long-nf-for-id⇔≡𝟙⊎≡𝟘

-- A type- and resource-preserving procedure that takes a well-typed,
-- well-resourced term to one of its η-long normal forms.
--
-- The procedure makes certain assumptions about types with
-- η-equality.

η-long-normal-forms′ = Graded.FullReduction.fullRedTerm

-- The conditions for existence of η-long normal forms are satisfied
-- for the unit semiring (which is defined under the assumption that
-- 0_M is not allowed).

unit-full-reduction-assumptions =
  Graded.Modality.Instances.Unit.full-reduction-assumptions

-- The conditions are satisfied for the erasure semiring if "Σ_&,0^q
-- is allowed" implies that 0_M is allowed.

erasure-full-reduction-assumptions =
  Graded.Modality.Instances.Erasure.Properties.full-reduction-assumptions

-- The conditions are satisfied for the affine types semiring if
-- "Σ_&,0^q is allowed" implies that 0_M is allowed, and Σ_&,ω^q is
-- not allowed.

affine-full-reduction-assumptions =
  Graded.Modality.Instances.Affine.full-reduction-assumptions

-- The conditions are satisfied for the linear types semiring if
-- strong unit types are not allowed (or can be used as sinks), weak
-- unit types do not come with η-equality, Σ_&,0^q is not allowed, and
-- Σ_&,ω^q is not allowed.

linear-full-reduction-assumptions =
  Graded.Modality.Instances.Linearity.full-reduction-assumptions

-- The conditions are satisfied for the linear or affine types
-- semiring if strong unit types are not allowed (or can be used as
-- sinks), weak unit types do not come with η-equality, Σ_&,0^q is not
-- allowed, Σ_&,01^q is not allowed, and Σ_&,ω^q is not allowed.

linear-or-affine-full-reduction-assumptions =
  Graded.Modality.Instances.Linear-or-affine.full-reduction-assumptions
