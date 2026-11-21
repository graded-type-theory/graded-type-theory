------------------------------------------------------------------------
-- A combined soundness and non-interference property for product
-- modalities.
------------------------------------------------------------------------

-- We use a bounded distributive lattice of security levels as the left
-- modality. The top element represents high security (secret)
-- information while the bottom element represents low security (public)
-- information. The same lattice is used for the modes to represent the
-- security clearence of the user.
-- The right modality is any modality with a well-behaved zero and
-- support for subtraction with zero/one as modes.

open import Configuration-types
open import Graded.Modality
import Graded.Mode.Instances.Bounded-distributive-lattice
open import Graded.Heap.Assumptions
import Graded.Mode
import Graded.Modality.Instances.Bounded-distributive-lattice
import Graded.Mode.Instances.Product
import Graded.Mode.Instances.Zero-one
import Graded.Mode.Instances.Zero-one.Variant
import Graded.Modality.Instances.Product
import Graded.Modality.Instances.Bounded-distributive-lattice
import Tools.PropositionalEquality as PE
open import Graded.Modality.Properties.Subtraction
open import Tools.Algebra
open import Tools.Function
open import Tools.Product
open import Tools.Relation

module Graded.Heap.Product
  {a b} {L : Set a} {M : Set b}
  (L′ : Bounded-distributive-lattice L)
  (𝕄 : Modality M)
  (open Bounded-distributive-lattice L′ using (⊤; ⊥; ⊥≤; ≤⊤))
  (is-⊤? : ∀ p → Dec (p PE.≡ ⊤))
  (not-trivial : ⊥ PE.≢ ⊤)
  -- 𝕄 supports subtraction and has a well-behaved zero.
  (supports-subtraction₂ : Supports-subtraction 𝕄)
  ⦃ 𝟘-well-behaved : Has-well-behaved-zero _ 𝕄 ⦄
  (open Graded.Mode.Instances.Bounded-distributive-lattice L′ is-⊤?
    using (bounded-distributive-lattice-isMode))
  (open Modality 𝕄 using (𝟘; 𝟙))
  (open Graded.Mode.Instances.Zero-one.Variant 𝕄)
  (open Graded.Mode.Instances.Zero-one 𝟘ᵐ-Allowed
    using (Zero-one-isMode; 𝟘ᵐ-allowed→¬Trivialᵐ; Mode; 𝟙ᵐ; ⌞𝟙⌟))
  (open Graded.Mode.Instances.Product
    bounded-distributive-lattice-isMode Zero-one-isMode
    (not-trivial ∘→ Graded.Mode.IsMode.Trivial→Trivialᵐ bounded-distributive-lattice-isMode )
    (𝟘ᵐ-allowed→¬Trivialᵐ _))
  (open Graded.Modality.Instances.Bounded-distributive-lattice L L′ is-⊤?)
  (open Graded.Modality.Instances.Product modality 𝕄)
  (open Graded.Mode (L × Mode) Product-modality)
  (open IsMode Product-isMode hiding (𝟙ᵐ; 𝟘ᵐ; ⌞𝟙⌟))
  (open Modality Product-modality hiding (𝟘; 𝟙))
  (C : Configuration Product-isMode)
  (open Configuration C)
  (Level-not-allowed : ¬ Level-allowed)
  -- Quotients are not allowed.
  (Quot-not-allowed : ¬ Quot-allowed)
  -- An assumption if weak unit with η is allowed.
  (Unitʷ-η→ : ∀ {m p q} → Unitʷ-η → Unitrec-allowed m p q →
    ⌜ m ⌝ PE.≢ (⊤ , 𝟘) → p ≤ (⊤ , 𝟘))
  -- The security level programs should be run in
  (ℓ₀ : L)
  ⦃ no-nr : Nr-not-available-GLB ⦄
  where

open import Tools.Empty hiding (⊥)
open import Tools.Function
open import Tools.Level hiding (ℓ₀)
open import Tools.Nat using (Nat)
open import Tools.Product
open import Tools.Sum

private
  module L′ = Graded.Modality.Instances.Bounded-distributive-lattice L L′ is-⊤?

  𝕃 : Modality L
  𝕃 = L′.modality

  module M = Modality 𝕄
  module L = Modality 𝕃

open import Configuration-types.Erased-matches
open import Configuration-types.Natrec Product-modality
open import Configuration-types.Omega Product-modality

open import Definition.Untyped (L × M)
open import Definition.Untyped.Neutral (L × M) TC⁻
open import Definition.Untyped.Neutral.Atomic (L × M) TC⁻
open import Definition.Untyped.Inversion (L × M)
open import Definition.Untyped.Properties (L × M)
open import Definition.Untyped.Whnf (L × M) TC⁻
open import Definition.Typed TC
open import Definition.Typed.Consequences.Canonicity TC
open import Definition.Typed.EqRelInstance TC
open import Definition.Typed.Inversion TC
open import Definition.Typed.Properties TC
open import Definition.LogicalRelation.Fundamental.Reducibility TC
open import Definition.LogicalRelation.Substitution.Introductions.Nat TC
open import Definition.LogicalRelation.Unary TC

open import Graded.Context Product-modality
open import Graded.Context.Properties Product-modality
open import Graded.Context.Weakening Product-modality
open import Graded.Modality.Omega-instances
import Graded.Modality.Properties 𝕄 as MP
import Graded.Modality.Properties 𝕃 as LP
open import Graded.Modality.Properties Product-modality
open import Graded.Usage C
open import Graded.Usage.Inversion C
open import Graded.Usage.Properties C

open LP.Addition≡Meet L′.+≡∧
  renaming (supports-subtraction to supports-subtraction₁)

private

  ∣ε∣ : L × M
  ∣ε∣ = ℓ₀ , 𝟙

-- The assumptions used to prove termination hold.

non-interference-assumptions : Assumptions C ∣ε∣
non-interference-assumptions = record
   { Level-not-allowed = Level-not-allowed
   ; Quot-not-allowed = Quot-not-allowed
   ; subtraction-ok =
       Product-supports-subtraction supports-subtraction₁
         supports-subtraction₂
   ; Unitʷ-η→ = Unitʷ-η→
   ; natrec-mode-ok = inj₂ no-nr
   }

open Assumptions non-interference-assumptions
  hiding (Quot-not-allowed; Unitʷ-η→)

open import Graded.Heap.Untyped C factoring-nr ∣ε∣ hiding (_~⟨_⟩_)
open import Graded.Heap.Untyped.Properties C factoring-nr ∣ε∣
open import Graded.Heap.Usage C factoring-nr ∣ε∣ hiding (_≤ʰ_)
open import Graded.Heap.Usage.Inversion C factoring-nr ∣ε∣
open import Graded.Heap.Usage.Reduction
  C factoring-nr ∣ε∣ Unitʷ-η→
  (flip ¬[No-nr∧No-nr-glb] no-nr) Quot-not-allowed
open import Graded.Heap.Termination C ∣ε∣ non-interference-assumptions
open import Graded.Heap.Typed C factoring-nr ∣ε∣
open import Graded.Heap.Typed.Inversion C factoring-nr ∣ε∣
open import Graded.Heap.Typed.Reduction
  C factoring-nr ∣ε∣ Quot-not-allowed
open import Graded.Heap.Typed.Properties C factoring-nr ∣ε∣
open import Graded.Heap.Typed.Substitution C factoring-nr ∣ε∣
open import Graded.Heap.Reduction C factoring-nr ∣ε∣
open import Graded.Heap.Reduction.Properties C factoring-nr ∣ε∣

private variable
  k n m : Nat
  p p′ : M
  ℓ ℓ′ : L
  t t′ t″ u A : Term _
  γ δ η : Conₘ _
  Γ Δ : Con Term _
  H H′ H″ H‴ : Heap _ _
  ρ ρ′ ρ″ : Wk _ _
  S S′ : Stack _
  c : Cont _
  q r : L × M
  y : Ptr _

private instance

  -- An instance used in some lemmas below.

  or-empty-ε : {A : Set (a ⊔ b)} → A or-empty ε {A = Term}
  or-empty-ε = ε

------------------------------------------------------------------------
-- An alternative representation of heap lookups.

opaque

  -- An alternative representation of heap lookups.

  ↦-here-⇔ :
    (ℓ L.≤ ℓ₀ × p MP.- 𝟙 ≡ p′) ⇔
    (H ∙ ((ℓ , p) , t , ρ) ⊢ y0 ↦[ ∣ε∣ ] t , step ρ ⨾ H ∙ ((ℓ , p′) , t , ρ))
  ↦-here-⇔ =
    (λ (ℓ≤ℓ₀ , p-𝟙≡p′) → here (-≡′→-≡ ((p-q≡r⇔ .proj₂ (ℓ≤ℓ₀ , PE.refl)) , p-𝟙≡p′))) ,
    lemma
    where
    lemma :
      H ∙ ((ℓ , p) , t , ρ) ⊢ y0 ↦[ ∣ε∣ ] t′ , ρ′ ⨾ H′ ∙ ((ℓ , p′) , t″ , ρ″) →
      ℓ L.≤ ℓ₀ × p MP.- 𝟙 ≡ p′
    lemma (here p-q≡r) =
      let ℓ-ℓ₀≡ℓ , p-𝟙≡p′ = -≡→-≡′ p-q≡r
      in  p-q≡r⇔ .proj₁ ℓ-ℓ₀≡ℓ .proj₁ , p-𝟙≡p′

------------------------------------------------------------------------
-- The definition No-secret-matches and some related properties

-- The property of not having any secret matches.
--
-- For prodrec, a match is secret if it is done at a mode that is at
--   least as public as the current security level and the components
--   are used at a level that is more secret than the current security
--   level.
-- For unitrec, a match is secret if it is done at a mode that is at
--   least as public as the current security level and the match is
--   done at a level that is more secret than the current security
--   level.
-- For J and K, a match is secret if it is done at a mode that is at
--   least as public as the current security level and the
--   erased matches (for that mode) is not none.
-- For []-cong, a match is secret if it is done at a mode that is at
--   least as public as the current security level and the current
--   level is not 𝟘.
-- Note that all matches are allowed for the empty type.

record No-secret-matches : Set (a ⊔ b) where
  no-eta-equality
  field
    no-secret-prodrec :
      ∀ {m p q r} → m .proj₁ L.≤ ℓ₀ → Prodrec-allowed m r p q → r .proj₁ L.≤ ℓ₀
    no-secret-unitrec :
      ∀ {m p q} → m .proj₁ L.≤ ℓ₀ → ¬ Unitʷ-η → Unitrec-allowed m p q → p .proj₁ L.≤ ℓ₀
    no-secret-J :
      ∀ {m} → m .proj₁ L.≤ ℓ₀ → erased-matches-for-J m PE.≡ none
    no-secret-K :
      ∀ {m} → m .proj₁ L.≤ ℓ₀ → erased-matches-for-K m PE.≡ none
    no-secret-[]-cong :
      ∀ {s m} → m .proj₁ L.≤ ℓ₀ → []-cong-allowed-mode s m → ⊤ L.≤ ℓ₀

  opaque instance

    omega-allowed : Omega-allowed
    omega-allowed =
      erased-matches-for-JK-supports-ω
        (PE.subst (_≤ᵉᵐ some) (PE.sym (no-secret-J {m = _ , 𝟙ᵐ} LP.≤-refl)) _)

  -- If there are no secret matches then the multiplicity for Jₑ
  -- is equal to ⊥ , 𝟙.

  ∣J∣≡𝟙 :
    ∀ {m p q} → m .proj₁ L.≤ ℓ₀ → ∃ λ r → ∣J erased-matches-for-J ⌞ m ⌟ , p , q ∣≡ (⊥ , r)
  ∣J∣≡𝟙 {p} {q} m≤ℓ₀ =
    _ ,
    PE.subst₂ (λ x y → ∣J x , p , q ∣≡ y)
      (PE.sym $ no-secret-J m≤ℓ₀)
      (PE.cong (_, Has-omega.ω (With-omega→Has-omega omega-allowed) .proj₂)
        (LP.≤-antisym (≤⇔ .proj₁ (ω≤𝟙 ⦃ With-omega→Has-omega omega-allowed ⦄) .proj₁) (⊥≤ _)))
      J-none

  -- If there are no secret matches then the multiplicity for Kₑ
  -- is equal to 𝟙.

  ∣K∣≡𝟙 :
    ∀ {m p} → m .proj₁ L.≤ ℓ₀ → ∃ λ r → ∣K erased-matches-for-K ⌞ m ⌟ , p ∣≡ (⊥ , r)
  ∣K∣≡𝟙 {p} m≤ℓ₀ =
    _ ,
    PE.subst₂ (λ x y → ∣K x , p ∣≡ y)
      (PE.sym $ no-secret-K m≤ℓ₀)
      (PE.cong (_, Has-omega.ω (With-omega→Has-omega omega-allowed) .proj₂)
        (LP.≤-antisym (≤⇔ .proj₁ (ω≤𝟙 ⦃ With-omega→Has-omega omega-allowed ⦄) .proj₁) (⊥≤ _)))
      K-none

opaque

  -- If secret matches are not allowed, then any continuation that is
  -- well-resourced at a mode that is at least as public as the current
  -- level has a stack multiplicity that is bounded by (at least as
  -- public as) the current security level (assuming that the
  -- continuation is not equal to emptyrecₑ).

  no-secret-matchesᶜ :
    No-secret-matches →
    (∀ {n q} {t : Term n} {ρ} → c PE.≢ emptyrecₑ q t ρ) →
    r .proj₁ L.≤ ℓ₀ →
    γ ▸ᶜ[ ⌞ r ⌟ ] c →
    ∣ c ∣ᶜ[ ⌞ r ⌟ ]≡ q → q .proj₁ L.≤ ℓ₀
  no-secret-matchesᶜ _ _ _ _ ∘ₑ =
    ⊥≤ _
  no-secret-matchesᶜ _ _ _ _ fstₑ =
    ⊥≤ _
  no-secret-matchesᶜ _ _ _ _ sndₑ =
    ⊥≤ _
  no-secret-matchesᶜ ok _ r≤ℓ₀ ▸c prodrecₑ =
    No-secret-matches.no-secret-prodrec ok r≤ℓ₀
      (▸-inv-prodrecₑ ▸c .proj₂ .proj₂ .proj₁)
  no-secret-matchesᶜ ok _ r≤ℓ₀ ▸c (natrecₑ (has-nrₑ ⦃ has-nr ⦄)) =
    ⊥-elim (¬[Nr∧No-nr-glb] has-nr no-nr)
  no-secret-matchesᶜ ok _ r≤ℓ₀ ▸c (natrecₑ (no-nrₑ q-GLB)) =
     LP.≤-trans (LP.≤-reflexive (LP.≤-antisym
       (≤⇔ .proj₁ (q-GLB .proj₁ 0) .proj₁) (⊥≤ _))) (⊥≤ _)
  no-secret-matchesᶜ ok _ r≤ℓ₀ ▸c unitrecₑ =
    let _ , _ , Unit-ok , no-η , _ = ▸-inv-unitrecₑ ▸c
    in  No-secret-matches.no-secret-unitrec
          ok r≤ℓ₀ no-η Unit-ok
  no-secret-matchesᶜ _ er∉ _ _ emptyrecₑ =
    ⊥-elim (er∉ PE.refl)
  no-secret-matchesᶜ {q} ok _ r≤ℓ₀ _ (Jₑ x) =
    let open LP.≤-reasoning in begin
      q .proj₁ ≈⟨ PE.cong proj₁ (∣J∣ᶜ-functional x (No-secret-matches.∣J∣≡𝟙 ok r≤ℓ₀ .proj₂)) ⟩
      ⊥        ≤⟨ ⊥≤ _ ⟩
      ℓ₀       ∎
  no-secret-matchesᶜ {q} ok _ r≤ℓ₀ _ (Kₑ x) =
    let open LP.≤-reasoning in begin
      q .proj₁ ≈⟨ PE.cong proj₁ (∣K∣ᶜ-functional x (No-secret-matches.∣K∣≡𝟙 ok r≤ℓ₀ .proj₂)) ⟩
      ⊥        ≤⟨ ⊥≤ _ ⟩
      ℓ₀       ∎
  no-secret-matchesᶜ ok _ r≤ℓ₀ ▸c []-congₑ =
    No-secret-matches.no-secret-[]-cong ok r≤ℓ₀ (▸-inv-[]-congₑ ▸c .proj₁)
  no-secret-matchesᶜ _ _ _ _ qrecₑ =
    ⊥≤ _
  no-secret-matchesᶜ ok _ _ ▸c lowerₑ =
    ⊥≤ _
  no-secret-matchesᶜ _ _ _ ▸c sucₑ =
    ⊥-elim (▸-inv-sucₑ ▸c)

opaque

  -- If secret matches are not allowed, then any well-resourced stack
  -- that does not contain emptyrecₑ has a stack multiplicity that is
  -- bounded by (at least as public as) the current security level.

  no-secret-matches :
    No-secret-matches →
    (∀ {p} → ¬ emptyrec p ∈ S) →
    γ ▸ˢ S →
    ∣ S ∣≡ q → q .proj₁ L.≤ ℓ₀
  no-secret-matches _ _ ε ε = LP.≤-refl --≤-refl
  no-secret-matches {q} ok er∉ (▸ˢ∙ {p} ∣S∣≡p ▸c ▸S) ∣cS∣≡q =
    let q₁ , q₂ , ∣c∣≡q₁ , ∣S∣≡q₂ , q≡ = ∣∣∙-inv ∣cS∣≡q
        q₂≤ℓ₀ = no-secret-matches ok (λ er∈ → er∉ (there er∈)) ▸S ∣S∣≡q₂
        q₂≡p = ∣∣-functional ∣S∣≡q₂ ∣S∣≡p
        open LP.≤-reasoning
        p≤ℓ₀ = begin
          p .proj₁  ≡˘⟨ PE.cong proj₁ q₂≡p ⟩
          q₂ .proj₁ ≤⟨ q₂≤ℓ₀ ⟩
          ℓ₀ ∎
        q₁≤ℓ₀ = no-secret-matchesᶜ ok (λ { PE.refl → er∉ here}) p≤ℓ₀ ▸c
                  (PE.subst (λ m → ∣ _ ∣ᶜ[ ⌞ m ⌟ ]≡ q₁) q₂≡p ∣c∣≡q₁)
    in  begin
      q .proj₁                ≡⟨ PE.cong proj₁ q≡ ⟩
      q₂ .proj₁ L.· q₁ .proj₁ ≤⟨ LP.·-monotone q₂≤ℓ₀ q₁≤ℓ₀ ⟩
      ℓ₀ L.· ℓ₀               ≡⟨ ·-idem _ ⟩
      ℓ₀                      ∎

opaque

  -- A variant of the above property for well-typed and well-resourced
  -- states. Note that the stack is not assumed to not contain
  -- emptyrecₑ.

  no-secret-matches′ :
    No-secret-matches →
    ▸ ⟨ H , t , ρ , S ⟩ →
    ε ⊢ₛ ⟨ H , t , ρ , S ⟩ ∷ A →
    ∣ S ∣≡ q → q .proj₁ L.≤ ℓ₀
  no-secret-matches′ ok ▸s ⊢s ∣S∣≡q =
    no-secret-matches ok
      (⊢emptyrec∉S (λ _ → ¬Empty) ⊢s)
      (▸ₛ-inv ▸s .proj₂ .proj₂ .proj₂ .proj₂ .proj₂ .proj₂ .proj₂ .proj₁)
      ∣S∣≡q

-- A comparison relation for the grades in the heap.
-- H ≤ʰ p iff all quantities in the heap are bounded by p.

data _≤ʰ_ : (H : Heap k n) (p : M) → Set (a ⊔ b) where
  ε : ε ≤ʰ p
  _∙_ : H ≤ʰ p → q .proj₂ M.≤ p → H ∙ (q , t , ρ) ≤ʰ p
  _∙● : H ≤ʰ p → H ∙● ≤ʰ p

-- ℓ-equivalent heaps.
-- Heaps coinciding for all entries with securitly level at most p.

data _~⟨_⟩_ : (H : Heap k n) (ℓ : L) (H′ : Heap k n) → Set (a ⊔ b) where
  ε : ε ~⟨ ℓ ⟩ ε
  _∙_ : H ~⟨ ℓ ⟩ H′
      → (ℓ′ L.≤ ℓ → t PE.≡ u)
      → H ∙ ((ℓ′ , p) , t , ρ) ~⟨ ℓ ⟩ H′ ∙ ((ℓ′ , p) , u , ρ)
  _∙● : H ~⟨ ℓ ⟩ H′ → H ∙● ~⟨ ℓ ⟩ H′ ∙●

opaque

  -- Heap lookups respect ℓ-equivalence in a certain sense.
  -- Lookup at levels at most ℓ give the same result for ℓ-equivalent
  -- heaps and results in ℓ-equivalent heaps.

  ~⟨⟩-↦[] :
    H ~⟨ ℓ ⟩ H′ → H ⊢ y ↦[ ℓ′ , p ] t , ρ ⨾ H″ →
    ℓ′ L.≤ ℓ →
    ∃ λ H‴ → H′ ⊢ y ↦[ ℓ′ , p ] t , ρ ⨾ H‴ × H″ ~⟨ ℓ ⟩ H‴
  ~⟨⟩-↦[] ε ()
  ~⟨⟩-↦[] (H~H′ ∙ t≡u) (here p-q≡r) ℓ′≤ℓ =
    let ℓ-ℓ′≡ℓ″ , _ = -≡→-≡′ p-q≡r
    in  _ , PE.subst (λ x → _ ⊢ y0 ↦[ _ ] x , _ ⨾ _)
              (PE.sym (t≡u (LP.≤-trans (p-q≡r→p≤q∧r≡p ℓ-ℓ′≡ℓ″ .proj₁) ℓ′≤ℓ)))
              (here p-q≡r)
          , H~H′ ∙ λ _ → PE.refl
  ~⟨⟩-↦[] (H~H′ ∙ t≡u) (there d) ℓ′≤ℓ =
    let _ , d , H″~H‴ = ~⟨⟩-↦[] H~H′ d ℓ′≤ℓ
    in  _ , there d , H″~H‴ ∙ t≡u
  ~⟨⟩-↦[] (H~H′ ∙●) (there● d) ℓ′≤ℓ =
    let _ , d , H″~H‴ = ~⟨⟩-↦[] H~H′ d ℓ′≤ℓ
    in  _ , there● d , H″~H‴ ∙●

------------------------------------------------------------------------
-- The abstract machine semantics respects ℓ-equivalent heaps

opaque

  -- The abstract machine reduction _⇒ₑ_ respects ℓ-equivalence in a
  -- certain sense.
  -- One may replace the heap of a state with an ℓ-equivalent one and
  -- evaluate the same (up to ℓ-equivalence of the resulting heaps).

  ~⟨⟩-⇒ₑ :
    H ~⟨ ℓ ⟩ H′ →
    ⟨ H , t , ρ , S ⟩ ⇒ₑ ⟨ H″ , t′ , ρ′ , S′ ⟩ →
    ∃ λ H‴  → ⟨ H′ , t , ρ , S ⟩ ⇒ₑ ⟨ H‴ , t′ , ρ′ , S′ ⟩ × H″ ~⟨ ℓ ⟩ H‴
  ~⟨⟩-⇒ₑ H~H′ appₕ =
    _ , appₕ , H~H′
  ~⟨⟩-⇒ₑ H~H′ fstₕ =
    _ , fstₕ , H~H′
  ~⟨⟩-⇒ₑ H~H′ sndₕ =
    _ , sndₕ , H~H′
  ~⟨⟩-⇒ₑ H~H′ prodrecₕ =
    _ , prodrecₕ , H~H′
  ~⟨⟩-⇒ₑ H~H′ natrecₕ =
    _ , natrecₕ , H~H′
  ~⟨⟩-⇒ₑ H~H′ (unitrecₕ x) =
    _ , unitrecₕ x , H~H′
  ~⟨⟩-⇒ₑ H~H′ emptyrecₕ =
    _ , emptyrecₕ , H~H′
  ~⟨⟩-⇒ₑ H~H′ Jₕ =
    _ , Jₕ , H~H′
  ~⟨⟩-⇒ₑ H~H′ Kₕ =
    _ , Kₕ , H~H′
  ~⟨⟩-⇒ₑ H~H′ []-congₕ =
    _ , []-congₕ , H~H′
  ~⟨⟩-⇒ₑ H~H′ lowerₕ =
    _ , lowerₕ , H~H′
  ~⟨⟩-⇒ₑ H~H′ qrecₕ =
    _ , qrecₕ , H~H′

opaque

  -- The abstract machine reduction _⇾ₑ_ respects ℓ-equivalence in a
  -- certain sense if secret matches are not allowed.
  -- One may replace the heap of a state with an ℓ-equivalent one and
  -- evaluate the same (up to ℓ-equivalence of the resulting heaps).

  ~⟨⟩-⇾ₑ :
    No-secret-matches →
    ▸ ⟨ H , t , ρ , S ⟩ →
    ε ⊢ₛ ⟨ H , t , ρ , S ⟩ ∷ A →
    H ~⟨ ℓ₀ ⟩ H′ →
    ⟨ H , t , ρ , S ⟩ ⇾ₑ ⟨ H″ , t′ , ρ′ , S′ ⟩ →
    ∃ λ H‴ → ⟨ H′ , t , ρ , S ⟩ ⇾ₑ ⟨ H‴ , t′ , ρ′ , S′ ⟩ × H″ ~⟨ ℓ₀ ⟩ H‴
  ~⟨⟩-⇾ₑ ok ▸s ⊢s H~H′ (var ∣S∣≡q d) =
    let _ , d′ , H″~H‴ = ~⟨⟩-↦[] H~H′ d (no-secret-matches′ ok ▸s ⊢s ∣S∣≡q)
    in  _ , var ∣S∣≡q d′ , H″~H‴
  ~⟨⟩-⇾ₑ _ ▸s ⊢s H~H′ (⇒ₑ d) =
    let H‴ , d′ , H″~H‴ = ~⟨⟩-⇒ₑ H~H′ d
    in  H‴ , ⇒ₑ d′ , H″~H‴

opaque

  -- The abstract machine reduction _⇒ᵥ_ respects ℓ-equivalence in a
  -- certain sense.
  -- One may replace the heap of a state with an ℓ-equivalent one and
  -- evaluate the same (up to ℓ-equivalence of the resulting heaps).

  ~⟨⟩-⇒ᵥ :
    H ~⟨ ℓ ⟩ H′ →
    ⟨ H , t , ρ , S ⟩ ⇒ᵥ ⟨ H″ , t′ , ρ′ , S′ ⟩ →
    ∃ λ H‴ → ⟨ H′ , t , ρ , S ⟩ ⇒ᵥ ⟨ H‴ , t′ , ρ′ , S′ ⟩ × H″ ~⟨ ℓ ⟩ H‴
  ~⟨⟩-⇒ᵥ H~H′ (lamₕ x) =
    _ , lamₕ x , H~H′ ∙ (λ _ → PE.refl)
  ~⟨⟩-⇒ᵥ H~H′ prodˢₕ₁ =
    _ , prodˢₕ₁ , H~H′
  ~⟨⟩-⇒ᵥ H~H′ prodˢₕ₂ =
    _ , prodˢₕ₂ , H~H′
  ~⟨⟩-⇒ᵥ H~H′ (prodʷₕ x) =
    _ , prodʷₕ x , H~H′ ∙ (λ _ → PE.refl) ∙ λ _ → PE.refl
  ~⟨⟩-⇒ᵥ H~H′ zeroₕ =
    _ , zeroₕ , H~H′
  ~⟨⟩-⇒ᵥ H~H′ (sucₕ x x₁) =
    _ , sucₕ x x₁ , H~H′ ∙ (λ _ → PE.refl) ∙ λ _ → PE.refl
  ~⟨⟩-⇒ᵥ H~H′ starʷₕ =
    _ , starʷₕ , H~H′
  ~⟨⟩-⇒ᵥ H~H′ (unitrec-ηₕ x) =
    _ , unitrec-ηₕ x , H~H′
  ~⟨⟩-⇒ᵥ H~H′ rflₕⱼ =
    _ , rflₕⱼ , H~H′
  ~⟨⟩-⇒ᵥ H~H′ rflₕₖ =
    _ , rflₕₖ , H~H′
  ~⟨⟩-⇒ᵥ H~H′ rflₕₑ =
    _ , rflₕₑ , H~H′
  ~⟨⟩-⇒ᵥ H~H′ liftₕ =
    _ , liftₕ , H~H′
  ~⟨⟩-⇒ᵥ H~H′ (classₕ eq) =
    _ , classₕ eq , H~H′ ∙ λ _ → PE.refl
  ~⟨⟩-⇒ᵥ H~H′ (respₕ ok) =
    _ , respₕ ok , H~H′
  ~⟨⟩-⇒ᵥ H~H′ (setₕ ok) =
    _ , setₕ ok , H~H′

opaque

  -- The abstract machine reduction _⇒ₙ_ respects ℓ-equivalence in a
  -- certain sense.
  -- One may replace the heap of a state with an ℓ-equivalent one and
  -- evaluate the same (up to ℓ-equivalence of the resulting heaps).

  ~⟨⟩-⇒ₙ :
    H ~⟨ ℓ ⟩ H′ →
    ⟨ H , t , ρ , S ⟩ ⇒ₙ ⟨ H″ , t′ , ρ′ , S′ ⟩ →
    ∃ λ H‴ → ⟨ H′ , t , ρ , S ⟩ ⇒ₙ ⟨ H‴ , t′ , ρ′ , S′ ⟩ × H″ ~⟨ ℓ ⟩ H‴
  ~⟨⟩-⇒ₙ H~H′ (sucₕ x) =
    _ , sucₕ x , H~H′
  ~⟨⟩-⇒ₙ H~H′ (numₕ x) =
    _ , numₕ x , H~H′

opaque

  -- The abstract machine reduction _⇾_ respects ℓ-equivalence in a
  -- certain sense if secret matches are not allowed.
  -- One may replace the heap of a state with an ℓ-equivalent one and
  -- evaluate the same (up to ℓ-equivalence of the resulting heaps).

  ~⟨⟩-⇾ :
    No-secret-matches →
    ▸ ⟨ H , t , ρ , S ⟩ →
    ε ⊢ₛ ⟨ H , t , ρ , S ⟩ ∷ A →
    H ~⟨ ℓ₀ ⟩ H′ →
    ⟨ H , t , ρ , S ⟩ ⇾ ⟨ H″ , t′ , ρ′ , S′ ⟩ →
    ∃ λ H‴ → ⟨ H′ , t , ρ , S ⟩ ⇾ ⟨ H‴ , t′ , ρ′ , S′ ⟩ × H″ ~⟨ ℓ₀ ⟩ H‴
  ~⟨⟩-⇾ ok ▸s ⊢s H~H′ (⇾ₑ d) =
    let _ , d′ , H″~H‴ = ~⟨⟩-⇾ₑ ok ▸s ⊢s H~H′ d
    in  _ , ⇾ₑ d′ , H″~H‴
  ~⟨⟩-⇾ _ _ _ H~H′ (⇒ᵥ d) =
    let _ , d′ , H″~H‴ = ~⟨⟩-⇒ᵥ H~H′ d
    in  _ , ⇒ᵥ d′ , H″~H‴

opaque

  -- The abstract machine reduction _↠_ respects ℓ-equivalence in a
  -- certain sense if secret matches are not allowed.
  -- One may replace the heap of a state with an ℓ-equivalent one and
  -- evaluate the same (up to ℓ-equivalence of the resulting heaps).

  ~⟨⟩-↠ :
    No-secret-matches →
    ▸ ⟨ H , t , ρ , S ⟩ →
    ε ⊢ₛ ⟨ H , t , ρ , S ⟩ ∷ A →
    H ~⟨ ℓ₀ ⟩ H′ →
    ⟨ H , t , ρ , S ⟩ ↠ ⟨ H″ , t′ , ρ′ , S′ ⟩ →
    ∃ λ H‴ → ⟨ H′ , t , ρ , S ⟩ ↠ ⟨ H‴ , t′ , ρ′ , S′ ⟩ × H″ ~⟨ ℓ₀ ⟩ H‴
  ~⟨⟩-↠ ok ▸s ⊢s H~H′ (⇾ₑ d) =
    let _ , d′ , H″~H‴ = ~⟨⟩-⇾ₑ ok ▸s ⊢s H~H′ d
    in  _ , ⇾ₑ d′ , H″~H‴
  ~⟨⟩-↠ _ _ _ H~H′ (⇒ᵥ d) =
    let _ , d′ , H″~H‴ = ~⟨⟩-⇒ᵥ H~H′ d
    in  _ , ⇒ᵥ d′ , H″~H‴
  ~⟨⟩-↠ _ _ _ H~H′ (⇒ₙ d) =
    let _ , d′ , H″~H‴ = ~⟨⟩-⇒ₙ H~H′ d
    in  _ , ⇒ₙ d′ , H″~H‴

opaque

  -- The abstract machine reduction _⇾*_ respects ℓ-equivalence in a
  -- certain sense if secret matches are not allowed.
  -- One may replace the heap of a state with an ℓ-equivalent one and
  -- evaluate the same (up to ℓ-equivalence of the resulting heaps).

  ~⟨⟩-⇾* :
    No-secret-matches →
    ▸ ⟨ H , t , ρ , S ⟩ →
    ε ⊢ₛ ⟨ H , t , ρ , S ⟩ ∷ A →
    H ~⟨ ℓ₀ ⟩ H′ →
    ⟨ H , t , ρ , S ⟩ ⇾* ⟨ H″ , t′ , ρ′ , S′ ⟩ →
    ∃ λ H‴ → ⟨ H′ , t , ρ , S ⟩ ⇾* ⟨ H‴ , t′ , ρ′ , S′ ⟩ × H″ ~⟨ ℓ₀ ⟩ H‴
  ~⟨⟩-⇾* ok ▸s ⊢s H~H′ id =
    _ , id , H~H′
  ~⟨⟩-⇾* ok ▸s ⊢s H~H′ (_⇨_ {s₂ = record{}} x d) =
    let _  , x′ , H₀~H₁ = ~⟨⟩-⇾ ok ▸s ⊢s H~H′ x
        _ , d′ , H₂~H₃ = ~⟨⟩-⇾* ok (▸-⇾ ▸s x) (⊢ₛ-⇾ ⊢s x) H₀~H₁ d
    in  _ , (x′ ⇨ d′) , H₂~H₃

------------------------------------------------------------------------
-- Non-interference

private opaque

  -- A lemma used below about composing certain heap reductions.

  suc-red-lemma :
    ¬ Numeral u →
    Numeral t″ →
    t′ PE.≡ suc u →
    ⟨ H , t , ρ , S ⟩ ⇾* ⟨ H′ , t′ , ρ′ , ε ⟩ →
    ⟨ H′ , u , ρ′ , ε ⟩ ↠* ⟨ H″ , t″ , ρ″ , ε ⟩ →
    ⟨ H , t , ρ , S ⟩ ↠* ⟨ H″ , suc t″ , ρ″ , ε ⟩
  suc-red-lemma ¬num num PE.refl d₁ d₂ =
    ↠*-concat (⇾*→↠* d₁)
      (⇒ₙ sucₕ ¬num ⇨
      ↠*-concat (++sucₛ-↠* d₂) (⇒ₙ (numₕ num) ⇨ id))

-- A type used to state the non-interference theorem.

record Non-interference (H H′ : Heap 0 m) (t : Term n)
                        (ρ : Wk m n) (S : Stack m) : Set (a ⊔ b) where
  no-eta-equality
  constructor ni
  field
    {m′ n′} : Nat
    {H₁ H₂} : Heap 0 m′
    {env}   : Wk m′ n′
    {v}     : Term n′
    d₁      : ⟨ H , t , ρ , S ⟩ ↠* ⟨ H₁ , v , env , ε ⟩
    d₂      : ⟨ H′ , t , ρ , S ⟩ ↠* ⟨ H₂ , v , env , ε ⟩
    num     : Numeral v
    H₁~H₂   : H₁ ~⟨ ℓ₀ ⟩ H₂
    ▸s′     : ▸ ⟨ H₁ , v , env , ε ⟩

private opaque

  non-interfence-lemma :
    Dec (Numeral t) →
    Non-interference H H′ t ρ ε →
    H ~⟨ ℓ₀ ⟩ H′ →
    ▸ ⟨ H″ , t′ , ρ′ , S ⟩ →
    ⟨ H″ , t′ , ρ′ , S ⟩ ⇾* ⟨ H , suc t , ρ , ε ⟩ →
    ⟨ H‴ , t′ , ρ′ , S ⟩ ⇾* ⟨ H′ , suc t , ρ , ε ⟩ →
    Non-interference H″ H‴ t′ ρ′ S
  non-interfence-lemma (yes num) NI H~H′ ▸s d₁ d₂ =
    ni (⇾*→↠* d₁) (⇾*→↠* d₂) (sucₙ num) H~H′ (▸-⇾* ▸s d₁)
  non-interfence-lemma (no ¬num) NI H~H′ ▸s d d′ =
    let _ , _ , _ , _ , ∣ε∣≡ , ▸H , ▸t , ▸S , γ≤ = ▸ₛ-inv ▸s′
    in  ni (suc-red-lemma ¬num num PE.refl d d₁)
           (suc-red-lemma ¬num num PE.refl d′ d₂)
           (sucₙ num) H₁~H₂ (▸ₛ ∣ε∣≡ ▸H (sucₘ ▸t) ▸S γ≤)
    where
    open Non-interference NI

private opaque

  -- A lemma used to show the main non-interference theorem.
  -- If secret matches are not allowed then any well-resourced and
  -- well-typed state (of type ℕ) evaluates to some numeral and if the
  -- heap is replaced by an ℓ₀-equivalent one the new state evaluates
  -- to the same numeral and the heaps of the two final states are
  -- ℓ₀-equivalent.
  --
  -- The proof is done by induction over a structure representing the
  -- numeral that the term evaluates to. This structure is defined as
  -- part of a logical relation that is used elsewhere in the
  -- formalization. See Definition.LogicalRelation

  non-interference :
    No-secret-matches →
    ▸ ⟨ H , t , ρ , S ⟩ →
    ε ⊢ₛ ⟨ H , t , ρ , S ⟩ ∷ ℕ →
    H ~⟨ ℓ₀ ⟩ H′ →
    ε » ε ⊩ℕ u ∷ℕ → u PE.≡ ⦅ ⟨ H , t , ρ , S ⟩ ⦆ →
    Non-interference H H′ t ρ S
  non-interference ok ▸s ⊢s H~H′ (ℕₜ u ⇒*u ≅u (sucᵣ x)) PE.refl =
    let _ , _ , H , t , ρ , (d′ , _) , ≡u , v = whBisim-closed ⊢s ▸s (⇒*u , sucₙ)
    in  case subst-suc {t = wk ρ t} ≡u of λ where
      (inj₁ (x , ≡x)) →
        case PE.subst Value (wk-var ≡x .proj₂ .proj₁) v of λ ()
      (inj₂ (n′ , ≡suc , ≡n)) →
        let n″ , t≡ , ≡n′ = wk-suc ≡suc
            s≡ = ⇾*→≡ ⊢s d′
            H′ , d′₁ , H~H₁ = ~⟨⟩-⇾* ok ▸s ⊢s H~H′ d′
            _ , _ , ⊢H , ⊢t , ⊢S =  ⊢ₛ-inv (⊢ₛ-⇾* ⊢s d′)
            m , _ , γ , _ , ∣ε∣≡ , ▸H , ▸t , ▸ε , γ≤ = ▸ₛ-inv (▸-⇾* ▸s d′)
            ⊢n″ , _ = inversion-suc (⊢∷-cong ⊢t (PE.cong (λ x → wk ρ x [ H ]ₕ) t≡))
            invUsageSuc ▸n″ δ≤ = inv-usage-suc (PE.subst (_▸[_]_ γ ⌞ m ⌟) t≡ ▸t)
            IH = non-interference {H = H} {t = n″} {ρ = ρ} {S = ε}
                   ok (▸ₛ ∣ε∣≡ ▸H ▸n″ ▸ε (≤ᶜ-trans γ≤ (+ᶜ-monotoneˡ (·ᶜ-monotoneʳ (wk-≤ᶜ ρ δ≤)))))
                   (⊢ₛ ⊢H ⊢n″ ε) H~H₁
                    x (PE.sym (PE.trans (PE.cong (_[ H ]ₕ) ≡n′) ≡n))
        in  non-interfence-lemma (isNumeral? n″) IH H~H₁ ▸s
              (PE.subst (λ x → ⟨ _ , _ , _ , _ ⟩ ⇾* ⟨ H , x , ρ , ε ⟩) t≡ d′)
              (PE.subst (λ x → ⟨ _ , _ , _ , _ ⟩ ⇾* ⟨ H′ , x , ρ , ε ⟩) t≡ d′₁)

  non-interference ok ▸s ⊢s H~H′ (ℕₜ u ⇒*u ≅u zeroᵣ) PE.refl =
    let _ , _ , H , t , ρ , (d′ , _) , ≡u , v = whBisim-closed ⊢s ▸s (⇒*u , zeroₙ)
    in  case subst-zero {t = wk ρ t} ≡u of λ where
      (inj₁ (x , ≡x)) →
        let _ , t≡ , _ = wk-var ≡x
        in  case PE.subst Value t≡ v of λ ()
      (inj₂ ≡zero) →
        let _ , d″ , H″~H‴ = ~⟨⟩-⇾* ok ▸s ⊢s H~H′ d′
        in  ni (⇾*→↠* d′) (⇾*→↠* d″)
               (PE.subst Numeral (PE.sym (wk-zero ≡zero)) zeroₙ)
               H″~H‴ (▸-⇾* ▸s d′)

  non-interference ok ▸s ⊢s H~H′ (ℕₜ u ⇒*u ≅u (ne (neNfₜ neK _))) PE.refl =
    let neK = ne→ _ (ne⁻ neK)
        _ , _ , H , t , ρ , d′ , ≡u , v = whBisim-closed ⊢s ▸s (⇒*u , ne neK)
    in
    ⊥-elim $ Quot-not-allowed $ proj₁ $
    Higher-quotient-constructors-neutral⇔ .proj₁ $
    Value→¬Neutral (substValue (toSubstₕ H) (wkValue ρ v))
      (PE.subst (Neutral⁺ ε) (PE.sym ≡u) neK)

-- A type used to state the non-interference and soundness theorem.

record Soundness+Non-interference
       (H H′ : Heap 0 n) (t : Term n) : Set (a ⊔ b) where
  no-eta-equality
  constructor so
  field
    {m′ n′} : Nat
    {H₁ H₂} : Heap 0 m′
    {env}   : Wk m′ n′
    {v}     : Term n′
    d₁      : ⟨ H , t , id , ε ⟩ ↠* ⟨ H₁ , v , env , ε ⟩
    d₂      : ⟨ H′ , t , id , ε ⟩ ↠* ⟨ H₂ , v , env , ε ⟩
    num     : Numeral v
    H₁~H₂   : H₁ ~⟨ ℓ₀ ⟩ H₂
    H₁≤     : H₁ ≤ʰ 𝟘

opaque

  Non-interfrence→Soundness+Non-interference :
    Non-interference H H′ t id ε →
    Soundness+Non-interference H H′ t
  Non-interfrence→Soundness+Non-interference NI =
    let p , γ , δ , η , ∣ε∣≡ , ▸H , ▸n , ▸ε , γ≤ = ▸ₛ-inv ▸s′
    in  so d₁ d₂ num H₁~H₂ (𝟘▸H→H≤𝟘 (sub ▸H (begin
             γ                        ≤⟨ γ≤ ⟩
             p ·ᶜ wkConₘ env δ +ᶜ η   ≈⟨ +ᶜ-congˡ (▸ˢ-ε-inv ▸ε) ⟩
             p ·ᶜ wkConₘ env δ +ᶜ 𝟘ᶜ  ≈⟨ +ᶜ-identityʳ _ ⟩
             p ·ᶜ wkConₘ env δ        ≤⟨ ·ᶜ-monotoneʳ (wk-≤ᶜ env (inv-usage-numeral ▸n num)) ⟩
             p ·ᶜ wkConₘ env 𝟘ᶜ       ≡⟨ PE.cong (p ·ᶜ_) (wk-𝟘ᶜ env) ⟩
             p ·ᶜ 𝟘ᶜ                  ≈⟨ ·ᶜ-zeroʳ _ ⟩
             𝟘ᶜ                       ∎ )))
    where
    open ≤ᶜ-reasoning
    open Non-interference NI
    𝟘▸H→H≤𝟘 : 𝟘ᶜ ▸ʰ H → H ≤ʰ 𝟘
    𝟘▸H→H≤𝟘 {H = ε} ▸H = ε
    𝟘▸H→H≤𝟘 {H = H ∙ (p , t , ρ)} ▸H =
      let open ≤ᶜ-reasoning
          δ , η , ▸t , ▸H′ , p≤𝟘 , η≤ = ▸ʰ∙-inv ▸H
          H′≤ = 𝟘▸H→H≤𝟘 $ sub ▸H′ $ begin
            η                     ≤⟨ η≤ ⟩
            𝟘ᶜ +ᶜ p ·ᶜ wkConₘ ρ δ ≈⟨ +ᶜ-identityˡ _ ⟩
            p ·ᶜ wkConₘ ρ δ       ≤⟨ ·ᶜ-monotoneˡ p≤𝟘 ⟩
            (⊤ , 𝟘) ·ᶜ wkConₘ ρ δ ≈⟨ ·ᶜ-zeroˡ _ ⟩
            𝟘ᶜ ∎
      in  H′≤ ∙ ≤⇔ .proj₁ p≤𝟘 .proj₂
    𝟘▸H→H≤𝟘 {H = H ∙●} ▸H =
      let δ , _ , ▸H′ , δ≤𝟘 = ▸ʰ●-inv ▸H
      in  𝟘▸H→H≤𝟘 (sub ▸H′ δ≤𝟘) ∙●


opaque

  -- Soundness and non-interference for the abstract machine.
  -- Any well-typed and well-resourced program at security level ℓ₀
  -- and mode 𝟙ᵐ can be evaluated under two different (well-typed and
  -- well-resourced) heaps that are ℓ₀-equivalent to produce the same
  -- natural number and two ℓ₀-equivalent heaps (assuming that
  -- secret matches are not allowed). The resulting heap has all
  -- quantitavtive grades bounded by 𝟘.

  soundness+non-interference :
    No-secret-matches →
    γ ▸[ ℓ₀ , 𝟙ᵐ ] t →
    ε » Δ ⊢ t ∷ ℕ →
    γ ▸ʰ H →
    ε ⊢ʰ H ∷ Δ →
    H ~⟨ ℓ₀ ⟩ H′ →
    Soundness+Non-interference H H′ t
  soundness+non-interference {γ} ok ▸t ⊢t ▸H ⊢H H~H′ =
    let open ≤ᶜ-reasoning
        ▸s = ▸ₛ ε ▸H (▸-cong (PE.cong (_ ,_) (PE.sym ⌞𝟙⌟)) ▸t) ε $ begin
          γ             ≤⟨ ·ᶜ-increasing (≤⇔ .proj₂
                             (·-increasingʳ _ _ ,
                             MP.≤-reflexive (PE.sym (M.·-identityˡ _)))) ⟩
          ∣ε∣ ·ᶜ γ       ≈˘⟨ +ᶜ-identityʳ _ ⟩
          ∣ε∣ ·ᶜ γ +ᶜ 𝟘ᶜ ∎
        ⊢t′ = substHeapTerm ⊢H (⊢∷-cong ⊢t (PE.sym (wk-id _)))
        ⊢s = ⊢ₛ ⊢H ⊢t′ ε
        NI = non-interference ok ▸s ⊢s H~H′
               (⊩∷ℕ⇔ .proj₁ (reducible-⊩∷ (⊢⦅⦆ ⊢s) .proj₂))
               PE.refl
    in  Non-interfrence→Soundness+Non-interference NI
