------------------------------------------------------------------------
-- Graded modal type theory formalized in Agda
------------------------------------------------------------------------

module Everything where

------------------------------------------------------------------------
-- A small library

import Tools.Level
import Tools.Unit
import Tools.Sum
import Tools.Relation
import Tools.Product
import Tools.PropositionalEquality
import Tools.Empty
import Tools.Function
import Tools.Maybe
import Tools.String

import Tools.Reasoning.Preorder
import Tools.Reasoning.Equivalence
import Tools.Reasoning.PartialOrder
import Tools.Reasoning.PropositionalEquality

import Tools.Bool
import Tools.Nat
import Tools.Size
import Tools.Size.Instances
import Tools.Fin
import Tools.List
import Tools.Vec
import Tools.Algebra

------------------------------------------------------------------------
-- Graded modalities

import Graded.Modality
import Graded.Modality.Nr-instances
import Graded.Modality.Omega-instances

------------------------------------------------------------------------
-- Properties of the modality semiring

import Graded.Modality.Properties.PartialOrder
import Graded.Modality.Properties.Equivalence
import Graded.Modality.Properties.Meet
import Graded.Modality.Properties.Multiplication
import Graded.Modality.Properties.Addition
import Graded.Modality.Properties.Division
import Graded.Modality.Properties.Has-well-behaved-zero
import Graded.Modality.Properties.Star
import Graded.Modality.Properties.Greatest-lower-bound
import Graded.Modality.Properties.Natrec
import Graded.Modality.Properties.Subtraction
import Graded.Modality.Properties

------------------------------------------------------------------------
-- Some definitions that are re-exported from Definition.Untyped but
-- do not depend on that module's module parameter

import Definition.Untyped.NotParametrised

------------------------------------------------------------------------
-- Modality contexts and their properties

import Graded.Context
import Graded.Context.Properties.Equivalence
import Graded.Context.Properties.PartialOrder
import Graded.Context.Properties.Meet
import Graded.Context.Properties.Addition
import Graded.Context.Properties.Multiplication
import Graded.Context.Properties.Natrec
import Graded.Context.Properties.Star
import Graded.Context.Properties.Lookup
import Graded.Context.Properties.Update
import Graded.Context.Properties.Has-well-behaved-zero
import Graded.Context.Properties
import Graded.Context.Weakening

------------------------------------------------------------------------
-- Usage modes

import Graded.Mode

------------------------------------------------------------------------
-- Some mode structures

import Graded.Mode.Instances.Zero-one.Variant
import Graded.Mode.Instances.Zero-one
import Graded.Mode.Instances.Trivial

------------------------------------------------------------------------
-- The type theory's syntax

import Definition.Untyped
import Definition.Untyped.Inversion
import Definition.Untyped.Properties.NotParametrised
import Definition.Untyped.Properties
import Definition.Untyped.No-box-cong-Quot

------------------------------------------------------------------------
-- Configuration of the type and usage systems

import Configuration-types.Erased-matches
import Configuration-types.Natrec
import Configuration-types.Natrec.Instance
import Configuration-types.Omega
import Configuration-types
import Configuration-types.Instance.Type-configuration
import Configuration-types.Instance.Configuration

------------------------------------------------------------------------
-- Assumptions used to decide typing (for a class of terms) and usage

import Definition.Typechecking.Decidable.Assumptions
import Graded.Usage.Decidable.Assumptions

------------------------------------------------------------------------
-- Functions that construct configurations

import Configuration-types.Type-configuration
import Configuration-types.Configuration
import Configuration-types.Configuration.Zero-one

------------------------------------------------------------------------
-- More definitions related to syntax

import Definition.Untyped.Allowed-literal
import Definition.Untyped.Sup
import Definition.Typed.Decidable.Internal.Term
import Definition.Typed.Decidable.Internal.Weakening
import Definition.Typed.Decidable.Internal.Substitution.Primitive
import Definition.Typed.Decidable.Internal.Equality
import Definition.Untyped.Neutral
import Definition.Untyped.Whnf
import Definition.Untyped.Neutral.Atomic
import Definition.Untyped.Names-below
import Definition.Untyped.Identity
import Definition.Untyped.Quotient
import Definition.Untyped.Lift
import Definition.Untyped.Pi-Sigma
import Definition.Untyped.Pi
import Definition.Untyped.Sigma
import Definition.Untyped.Non-dependent
import Definition.Untyped.Unit
import Definition.Untyped.Nat
import Definition.Untyped.Empty
import Definition.Untyped.Bool.OK
import Definition.Untyped.Bool
import Definition.Untyped.Bool.Nr
import Definition.Untyped.Bool.Greatest-lower-bound
import Definition.Untyped.Erased.Eta
import Definition.Untyped.Erased.No-eta
import Definition.Untyped.Erased
import Definition.Untyped.Bool.Erased
import Definition.Untyped.Omega
import Definition.Untyped.Vec
import Definition.Untyped.List
import Definition.Untyped.Sum
import Graded.Derived.Unrestricted.Eta.Untyped

------------------------------------------------------------------------
-- The type theory, along with some basic properties

import Definition.Typed
import Definition.Typed.Size
import Definition.Typed.Reasoning.Term.Primitive
import Definition.Typed.Properties.Admissible.Var
import Definition.Typed.Properties.Well-formed
import Definition.Typed.Properties.Admissible.Level.Primitive
import Definition.Typed.Reasoning.Level
import Definition.Typed.Properties.Admissible.U.Primitive
import Definition.Typed.Inversion.Primitive
import Definition.Typed.Properties.Definition.Primitive
import Definition.Typed.Weakening
import Definition.Typed.Weakening.Definition
import Definition.Typed.Weakening.Combined
import Definition.Typed.Stability.Primitive
import Definition.Typed.Substitution.Primitive.Primitive
import Definition.Typed.Properties.Admissible.Erased.Primitive
import Definition.Typed.Properties.Admissible.Quotient.Primitive
import Definition.Typed.Well-formed
import Definition.Typed.Properties.Admissible.U
import Definition.Typed.Substitution.Primitive
import Definition.Typed.Properties.Admissible.Equality
import Definition.Typed.Properties.Admissible.Identity.Primitive
import Definition.Typed.Properties.Reduction
import Definition.Typed.Reasoning.Reduction
import Definition.Typed.Reasoning.Term
import Definition.Typed.Reasoning.Type
import Definition.Typed.Syntactic
import Definition.Typed.Properties.Admissible.Nat.Primitive
import Definition.Typed.Stability
import Definition.Typed.Inversion
import Definition.Typed.Properties.Admissible.Level
import Definition.Typed.Properties.Admissible.Lift
import Definition.Typed.Properties.Admissible.Pi-Sigma
import Definition.Typed.Properties.Admissible.Pi
import Definition.Typed.Properties.Admissible.Nat
import Definition.Typed.Properties.Admissible.Unit
import Definition.Typed.Properties.Admissible.Empty
import Definition.Typed.Properties.Admissible.Identity
import Definition.Typed.Properties.Admissible.Sigma
import Definition.Typed.Properties.Admissible.Non-dependent
import Definition.Typed.Properties.Admissible.Erased.Eta
import Definition.Typed.Properties.Admissible.Erased.No-eta
import Definition.Typed.Properties.Admissible.Erased
import Definition.Typed.Properties.Admissible.Quotient
import Definition.Typed.Properties.Admissible.Bool.OK
import Definition.Typed.Properties.Admissible.Omega
import Definition.Typed.Properties.Definition
import Definition.Typed.Properties.Transparentisation
import Definition.Typed.Substitution
import Definition.Typed.Properties
import Definition.Typed.Names-below
import Definition.Typed.EqualityRelation
import Definition.Typed.EqualityRelation.Instance
import Definition.Typed.EqRelInstance

------------------------------------------------------------------------
-- The usage relation

import Graded.Usage
import Graded.Usage.Weakening
import Graded.Usage.Inversion
import Graded.Usage.Properties
import Graded.Usage.Properties.Zero-one
import Graded.Usage.Restrictions.Satisfied
import Graded.Usage.Properties.Has-well-behaved-zero

------------------------------------------------------------------------
-- Grade substitutions

import Graded.Substitution
import Graded.Substitution.Properties
import Graded.Substitution.Properties.Zero-one

------------------------------------------------------------------------
-- Some derived definitions related to usage

-- Properties related to usage and certain type formers.
import Graded.Derived.Non-dependent
import Graded.Derived.Identity
import Graded.Derived.Unit
import Graded.Derived.Nat
import Graded.Derived.Empty
import Graded.Derived.Lift
import Graded.Derived.Pi-Sigma
import Graded.Derived.Pi
import Graded.Derived.Sigma
import Graded.Derived.Sigma.Zero-one
import Graded.Derived.Sup
import Graded.Derived.Erased.Usage.Eta
import Graded.Derived.Erased.Usage.No-eta
import Graded.Derived.Erased.Usage.No-eta.Zero-one
import Graded.Derived.Erased.Usage
import Graded.Derived.Erased.Usage.Zero-one
import Graded.Derived.Bool.Nr
import Graded.Derived.Bool.Greatest-lower-bound
import Graded.Derived.Bool.Erased
import Graded.Derived.Unrestricted.Eta.Usage
import Graded.Derived.Omega
import Graded.Derived.Omega.Zero-one
import Graded.Derived.Vec
import Graded.Derived.List
import Graded.Derived.Sum

------------------------------------------------------------------------
-- Assumptions used to state the theorems in Graded.FullReduction

import Graded.FullReduction.Assumptions

------------------------------------------------------------------------
-- Modality instances

-- Some structures that are not modalities.
import Graded.Modality.Instances.Set
import Graded.Modality.Instances.Set.Non-empty
import Graded.Modality.Instances.Set.Non-empty.Implementation

-- Modality pseudo-instances.
import Graded.Modality.Instances.LowerBounded
import Graded.Modality.Instances.BoundedStar
import Graded.Modality.Instances.Finite
import Graded.Modality.Instances.Recursive.Sequences
import Graded.Modality.Instances.Recursive
import Graded.Modality.Instances.Erasure
import Graded.Modality.Instances.Zero-one-many
import Graded.Modality.Instances.Bounded-distributive-lattice
import Graded.Modality.Instances.Set.Interval
import Graded.Modality.Instances.Product

-- Modality instances.
import Graded.Modality.Instances.Erasure.Modality
import Graded.Modality.Instances.Erasure.Properties
import Graded.Modality.Instances.Unit
import Graded.Modality.Instances.Affine
import Graded.Modality.Instances.Linearity
import Graded.Modality.Instances.Linearity.Properties
import Graded.Modality.Instances.Linear-or-affine
import Graded.Modality.Instances.Information-flow
import Graded.Modality.Instances.Zero-below-one
import Graded.Modality.Instances.Nat
import Graded.Modality.Instances.Nat-plus-infinity
import Graded.Modality.Instances.Exact-or-at-most
import
  Graded.Modality.Instances.Bounded-distributive-lattice.No-division
import
  Graded.Modality.Instances.Bounded-distributive-lattice.Nat-plus-infinity
import
  Graded.Modality.Instances.Bounded-distributive-lattice.Downward-closed
import Graded.Modality.Instances.Set.Interval.Implementation
import Graded.Modality.Instances.Relevancy

------------------------------------------------------------------------
-- Mode instances

import Graded.Mode.Instances.Bounded-distributive-lattice
import Graded.Modality.Instances.Bounded-distributive-lattice.Usage
import Graded.Mode.Instances.Product

------------------------------------------------------------------------
-- A non-mode instance

import Graded.Mode.Instances.Zero-one-many

------------------------------------------------------------------------
-- Modality morphisms and quantity translations

import Definition.Untyped.QuantityTranslation
import Definition.Untyped.QuantityTranslation.Identity
import Graded.Modality.Morphism
import Graded.Modality.Morphism.Examples
import Graded.Context.QuantityTranslation
import Graded.Mode.Instances.Zero-one.QuantityTranslation.Primitive
import Graded.Modality.Morphism.Type-configuration
import Graded.Modality.Morphism.Type-configuration.Examples
import Graded.Modality.Morphism.Configuration
import Graded.Modality.Morphism.Configuration.Examples
import Graded.Mode.Instances.Zero-one.QuantityTranslation
import Graded.Mode.Instances.Zero-one.QuantityTranslation.Identity
import Graded.Modality.Morphism.Forward-instances
import Graded.Modality.Morphism.Backward-instances
import Definition.Typed.QuantityTranslation
import Definition.Typed.With-equality-reflection
import Graded.Usage.QuantityTranslation
import Graded.Context.QuantityTranslation.Identity

------------------------------------------------------------------------
-- Properties of the type theory

-- The logical relation for reducibility.
import Definition.LogicalRelation.Weakening.Restricted
import Definition.LogicalRelation
import Definition.LogicalRelation.Properties.Kit
import Definition.LogicalRelation.Properties.Quotient
import Definition.LogicalRelation.Properties.Whnf
import Definition.LogicalRelation.Properties.Primitive
import Definition.LogicalRelation.Properties.Reflexivity
import Definition.LogicalRelation.Unary
import Definition.LogicalRelation.Properties.Escape
import Definition.LogicalRelation.ShapeView
import Definition.LogicalRelation.Irrelevance
import Definition.LogicalRelation.Properties.Conversion
import Definition.LogicalRelation.Properties.Embedding
import Definition.LogicalRelation.Properties.Symmetry
import Definition.LogicalRelation.Properties.Neutral
import Definition.LogicalRelation.Properties.Transitivity
import Definition.LogicalRelation.Properties.Reduction
import Definition.LogicalRelation.Properties
import Definition.LogicalRelation.Weakening
import Definition.LogicalRelation.Weakening.Definition
import Definition.LogicalRelation.Hidden
import Definition.LogicalRelation.Hidden.Restricted

-- The logical relation for validity.
import Definition.LogicalRelation.Substitution

-- The fundamental lemma of the logical relations.
import Definition.LogicalRelation.Substitution.Introductions.Var
import Definition.LogicalRelation.Substitution.Introductions.Level
import Definition.LogicalRelation.Substitution.Introductions.Universe
import Definition.LogicalRelation.Substitution.Introductions.Definition
import Definition.LogicalRelation.Substitution.Introductions.Empty
import Definition.LogicalRelation.Substitution.Introductions.Emptyrec
import Definition.LogicalRelation.Substitution.Introductions.Unit
import Definition.LogicalRelation.Substitution.Introductions.Lift
import Definition.LogicalRelation.Substitution.Introductions.Nat
import Definition.LogicalRelation.Substitution.Introductions.Pi-Sigma
import Definition.LogicalRelation.Substitution.Introductions.Pi
import
  Definition.LogicalRelation.Substitution.Introductions.Sigma.Strong
import Definition.LogicalRelation.Substitution.Introductions.Sigma.Weak
import Definition.LogicalRelation.Substitution.Introductions.Sigma
import Definition.LogicalRelation.Substitution.Introductions.Erased
import Definition.LogicalRelation.Substitution.Introductions.Identity
import Definition.LogicalRelation.Substitution.Introductions.Quotient
import Definition.LogicalRelation.Substitution.Introductions
import Definition.LogicalRelation.Fundamental
import Definition.LogicalRelation.Fundamental.Reducibility.Restricted
import Definition.LogicalRelation.Fundamental.Reducibility

-- Some consequences of the fundamental lemma.
import Definition.Typed.Consequences.Injectivity
import Definition.Typed.Consequences.Inequality
import Definition.Typed.Consequences.Inversion
import Definition.Typed.Consequences.Equality
import Definition.Typed.Consequences.Canonicity
import Definition.Typed.Consequences.Reduction
import Definition.Typed.Consequences.Admissible.Pi
import Definition.Typed.Consequences.Admissible.Sigma
import Definition.Typed.Consequences.Inversion.Erased
import Definition.Typed.Consequences.Inversion.Erased.Eta
import Definition.Typed.Consequences.Inversion.Erased.No-eta
import Definition.Typed.Consequences.NeTypeEq
import Definition.Typed.Consequences.Transparentisation
import Definition.Typed.Consequences.Universe
import Graded.Derived.Unrestricted.Eta.Typed

-- A simplified version of the logical relation for types
import Definition.LogicalRelation.Simplified

-- Algorithmic equality.
import Definition.Conversion
import Definition.Conversion.Whnf
import Definition.Conversion.Reduction
import Definition.Conversion.Level
import Definition.Conversion.Soundness
import Definition.Conversion.Inversion
import Definition.Conversion.Stability
import Definition.Conversion.Conversion
import Definition.Conversion.Symmetry
import Definition.Conversion.Transitivity
import Definition.Conversion.Weakening
import Definition.Conversion.Lift
import Definition.Conversion.Universe
import Definition.Conversion.Decidable
import Definition.Conversion.EqRelInstance
import Definition.Conversion.Consequences.Completeness
import Definition.Conversion.Consequences.InverseUniv
import Definition.Conversion.Consequences.Var
import Definition.Untyped.Normal-form
import Definition.Typed.Eta-long-normal-form
import Definition.Conversion.FullReduction

-- An "internal" type-checker.
import Definition.Typed.Decidable.Internal.Constraint
import Definition.Typed.Decidable.Internal.Monad
import Definition.Typed.Decidable.Internal.Substitution
import Definition.Typed.Decidable.Internal.Universe-level
import Definition.Typed.Decidable.Internal.Tests
import Definition.Typed.Decidable.Internal.Context
import Definition.Typed.Decidable.Internal
import Definition.Typed.Decidable.Internal.Examples

-- Some code that uses the internal type-checker.
import Definition.Typed.Consequences.Consistency
import Definition.Typed.Consequences.Admissible.Erased
import Definition.Typed.Consequences.Admissible.Identity
import Definition.Typed.Consequences.Admissible.Bool
import Definition.Typed.Consequences.Admissible.Bool.Erased
import Definition.Typed.Consequences.Admissible.Bool.Nr
import Definition.Typed.Consequences.Admissible.Bool.Greatest-lower-bound
import Definition.Typed.Consequences.Admissible.Vec
import Definition.Typed.Consequences.Admissible.List
import Definition.Typed.Consequences.Admissible.Sum
import Definition.Typed.Consequences.Admissible

-- Bidirectional typechecking.
import Definition.Typechecking
import Definition.Typechecking.Deterministic
import Definition.Typechecking.Soundness
import Definition.Typechecking.Completeness

-- Decidability of typing (given certain assumptions).
import Definition.Typed.Decidable.Equality
import Definition.Typed.Decidable.Reduction
import Definition.Typechecking.Decidable
import Definition.Typed.Decidable

------------------------------------------------------------------------
-- Decidability of usage (given certain assumptions)

import Graded.Usage.Decidable
import Graded.Substitution.Decidable

------------------------------------------------------------------------
-- A combination of typing and usage

-- A combination of typing and usage for the erasure modality with
-- modes.

import Graded.Modality.Instances.Erasure.Combined
import Graded.Modality.Instances.Erasure.Combined.Properties
import Graded.Modality.Instances.Erasure.Combined.Equivalent
import Graded.Modality.Instances.Erasure.Combined.Erased

------------------------------------------------------------------------
-- Some examples related to some modality instances

import Graded.Modality.Instances.Affine.Examples.Bad.Nr
import Graded.Modality.Instances.Affine.Examples.Bad.No-nr
import Graded.Modality.Instances.Affine.Examples.Good.Nr
import Graded.Modality.Instances.Affine.Examples.Good.Greatest-lower-bound
import Graded.Modality.Instances.Linear-or-affine.Examples.Bad.Nr
import Graded.Modality.Instances.Linear-or-affine.Examples.Bad.No-nr
import Graded.Modality.Instances.Linear-or-affine.Examples.Good.Nr
import Graded.Modality.Instances.Linear-or-affine.Examples.Good.Greatest-lower-bound
import Graded.Modality.Instances.Linearity.Examples.Bad.Nr
import Graded.Modality.Instances.Linearity.Examples.Bad.No-nr
import Graded.Modality.Instances.Linearity.Examples.Good.Nr
import Graded.Modality.Instances.Linearity.Examples.Good.Greatest-lower-bound
import Graded.Modality.Instances.Nat-plus-infinity.Examples

------------------------------------------------------------------------
-- Subject reduction for modalities

import Graded.Reduction
import Graded.Reduction.Zero-one
import Graded.Reduction.Necessary
import Graded.FullReduction

------------------------------------------------------------------------
-- Extended modalities

import Graded.Modality.Extended
import Graded.Modality.Extended.K-allowed
import Graded.Modality.Extended.K-not-allowed.Erased-matches
import Graded.Modality.Extended.K-not-allowed.Some-erased-matches
import Graded.Modality.Extended.K-not-allowed.Only-some-erased-matches
import
  Graded.Modality.Extended.K-not-allowed.Only-some-erased-matches.Quotients
import Graded.Modality.Extended.K-not-allowed.No-erased-matches

------------------------------------------------------------------------
-- A case study: erasure

-- The target language.
import Graded.Erasure.Target
import Graded.Erasure.Target.Properties.Weakening
import Graded.Erasure.Target.Properties.Substitution
import Graded.Erasure.Target.Properties.Reduction
import Graded.Erasure.Target.Properties
import Graded.Erasure.Target.Reasoning
import Graded.Erasure.Target.Non-terminating

-- Extraction.
import Graded.Erasure.Extraction
import Graded.Erasure.Extraction.Properties
import Graded.Erasure.Extraction.Properties.Usage
import Graded.Erasure.Extraction.Non-terminating

-- The logical relation for erasure.
import Graded.Erasure.LogicalRelation.Assumptions
import Graded.Erasure.LogicalRelation.Assumptions.Reasoning
import Graded.Erasure.LogicalRelation
import Graded.Erasure.LogicalRelation.Conversion
import Graded.Erasure.LogicalRelation.Irrelevance
import Graded.Erasure.LogicalRelation.Reduction
import Graded.Erasure.LogicalRelation.Hidden
import Graded.Erasure.LogicalRelation.Value

-- The fundamental lemma of the logical relation for erasure.
import Graded.Erasure.LogicalRelation.Fundamental.Level
import Graded.Erasure.LogicalRelation.Fundamental.Lift
import Graded.Erasure.LogicalRelation.Fundamental.Empty
import Graded.Erasure.LogicalRelation.Fundamental.Nat
import Graded.Erasure.LogicalRelation.Fundamental.Pi-Sigma
import Graded.Erasure.LogicalRelation.Fundamental.Unit
import Graded.Erasure.LogicalRelation.Fundamental.Identity
import Graded.Erasure.LogicalRelation.Fundamental.Quotient
import Graded.Erasure.LogicalRelation.Fundamental.Universe
import Graded.Erasure.LogicalRelation.Fundamental.Assumptions
import Graded.Erasure.LogicalRelation.Fundamental

-- Soundness of extraction.
import Graded.Erasure.SucRed
import Graded.Erasure.Consequences.Soundness
import Graded.Erasure.Consequences.Soundness.Erased-matches
import Graded.Erasure.LogicalRelation.Fundamental.Counterexample

-- Some consequences of the fundamental lemma.
import Graded.Erasure.Consequences.Non-interference
import Graded.Erasure.Consequences.Identity
import Graded.Erasure.Consequences.Resurrectable

-- Some examples related to the erasure modality and extraction.
import Graded.Erasure.Examples

------------------------------------------------------------------------
-- A result related to neutral terms and usage

import Graded.Neutral

------------------------------------------------------------------------
-- Some discussion of under what circumstances a []-cong combinator
-- can be defined

import Graded.Has-box-cong
import Graded.Has-box-cong.Lemmas
import Graded.Has-box-cong.Equivalent.For-level
import Graded.Has-box-cong.Equivalent
import Graded.Has-box-cong.Definable.J
import Graded.Has-box-cong.Definable
import Graded.Modify-box-cong-or-J.Configuration
import Graded.Modify-box-cong-or-J

------------------------------------------------------------------------
-- Soundness of extraction via extended type theories

import Graded.Erasure.Consequences.Soundness.Extended-type-theory

------------------------------------------------------------------------
-- A resource aware abstract machine

-- The abstract machine
import Graded.Heap.Untyped
import Graded.Heap.Untyped.Properties
import Graded.Heap.Reduction
import Graded.Heap.Reduction.Inversion
import Graded.Heap.Reduction.Properties
import Graded.Heap.Reduction.Reasoning

-- Typing for the abstract machine
import Graded.Heap.Typed
import Graded.Heap.Typed.Substitution
import Graded.Heap.Typed.Weakening
import Graded.Heap.Typed.Inversion
import Graded.Heap.Typed.Properties
import Graded.Heap.Typed.Reduction

-- Usage for the abstract machine
import Graded.Heap.Usage
import Graded.Heap.Usage.Inversion
import Graded.Heap.Usage.Weakening
import Graded.Heap.Usage.Properties
import Graded.Heap.Usage.Properties.Zero-one
import Graded.Heap.Usage.Reduction
import Graded.Heap.Usage.Reduction.Zero-one

-- Assumptions used to prove some properties of the abstract machine
import Graded.Heap.Assumptions

-- Other properties of the abstract machine
import Graded.Heap.Normalization
import Graded.Heap.Bisimilarity
import Graded.Heap.Termination
import Graded.Heap.Termination.Zero-one

-- Resource correctness of the abstract machine
import Graded.Heap.Soundness
import Graded.Heap.Soundness.Counterexample

-- A non-interference property stated using the abstract machine
import Graded.Heap.Non-interference
import Graded.Heap.Non-interference.Examples

-- A combined resource correctness and non-interference property
import Graded.Heap.Product

-- Examples related to the abstract machine
import Graded.Heap.Examples
import Graded.Heap.Examples.Linearity

------------------------------------------------------------------------
-- Some applications

-- An application: consistent negative axioms preserve canonicity.
import Application.NegativeAxioms.NegativeType
import Application.NegativeAxioms.NegativeContext
import Application.NegativeAxioms.Canonicity

-- An application: consistent negative or erased axioms preserve
-- canonicity (if erased matches are not allowed).
import Application.NegativeOrErasedAxioms.NegativeOrErasedType
import Application.NegativeOrErasedAxioms.NegativeOrErasedContext
import Application.NegativeOrErasedAxioms.Canonicity
import Application.NegativeOrErasedAxioms.Canonicity.ErasedMatches

------------------------------------------------------------------------
-- Pointers to code related to papers

-- "A Graded Modal Dependent Type Theory with a Universe and Erasure,
-- Formalized"
import README.Graded-type-theory

-- "Normalisation for First-Class Universe Levels"
import README.First-class-universe-levels

-- "A Formalization of Opaque Definitions for a Dependent Type Theory"
import README.Opaque-definitions

-- "On Recursion in Graded Modal Type Theory"
import README.Recursion
