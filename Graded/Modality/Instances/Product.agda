------------------------------------------------------------------------
-- Pairs of modalities are themselves modalities
------------------------------------------------------------------------

open import Graded.Modality

module Graded.Modality.Instances.Product
  {a₁ a₂} {M₁ : Set a₁} {M₂ : Set a₂}
  (𝕄₁ : Modality M₁) (𝕄₂ : Modality M₂)
  where

open import Tools.Algebra
open import Tools.Function
open import Tools.Level
open import Tools.Nat using (Sequence; 1+)
open import Tools.Product
open import Tools.PropositionalEquality
open import Tools.Relation
open import Tools.Reasoning.PropositionalEquality
open import Tools.Sum as ⊎

import Graded.Modality.Properties

private
  module 𝕄₁ = Modality 𝕄₁
  module 𝕄₂ = Modality 𝕄₂
  module MP₁ = Graded.Modality.Properties 𝕄₁
  module MP₂ = Graded.Modality.Properties 𝕄₂

private variable
  z z₁ z₂ s s₁ s₂ n n₁ n₂ p q r : M₁ × M₂
  pᵢ : Sequence _

------------------------------------------------------------------------
-- The modality structure

-- An alternative representation of equality for the modality

_≈_ : (p q : M₁ × M₂) → Set (a₁ ⊔ a₂)
p ≈ q = p .proj₁ ≡ q .proj₁ × p .proj₂ ≡ q .proj₂

-- The alternative equality is equivalent to propositional equality

opaque

  ≈→≡ : p ≈ q → p ≡ q
  ≈→≡ (refl , refl) = refl

opaque

  ≡→≈ : p ≡ q → p ≈ q
  ≡→≈ refl = refl , refl

-- The modality structure

Product-modality : Modality (M₁ × M₂)
Product-modality = record
  { _+_ = 𝕄₁._+_ ⊗ 𝕄₂._+_
  ; _·_ = 𝕄₁._·_ ⊗ 𝕄₂._·_
  ; _∧_ = 𝕄₁._∧_ ⊗ 𝕄₂._∧_
  ; 𝟘 = 𝕄₁.𝟘 , 𝕄₂.𝟘
  ; 𝟙 = 𝕄₁.𝟙 , 𝕄₂.𝟙
  ; +-·-Semiring = record
    { isSemiringWithoutAnnihilatingZero = record
      { +-isCommutativeMonoid = record
        { isMonoid = record
          { isSemigroup = record
            { isMagma = record
              { isEquivalence = isEquivalence
              ; ∙-cong = cong₂ _
              }
            ; assoc = λ _ _ _ → ≈→≡ (𝕄₁.+-assoc _ _ _ , 𝕄₂.+-assoc _ _ _)
            }
          ; identity =
             (λ _ → ≈→≡ (𝕄₁.+-identityˡ _ , 𝕄₂.+-identityˡ _))
            , λ _ → ≈→≡ (𝕄₁.+-identityʳ _ , 𝕄₂.+-identityʳ _)
          }
        ; comm = λ _ _ → ≈→≡ (𝕄₁.+-comm _ _ , 𝕄₂.+-comm _ _)
        }
      ; *-cong = cong₂ _
      ; *-assoc = λ _ _ _ → ≈→≡ (𝕄₁.·-assoc _ _ _ , 𝕄₂.·-assoc _ _ _)
      ; *-identity =
         (λ _ → ≈→≡ (𝕄₁.·-identityˡ _ , 𝕄₂.·-identityˡ _))
        , λ _ → ≈→≡ (𝕄₁.·-identityʳ _ , 𝕄₂.·-identityʳ _)
      ; distrib =
         (λ _ _ _ → ≈→≡ (𝕄₁.·-distribˡ-+ _ _ _ , 𝕄₂.·-distribˡ-+ _ _ _))
        , λ _ _ _ → ≈→≡ (𝕄₁.·-distribʳ-+ _ _ _ , 𝕄₂.·-distribʳ-+ _ _ _)
      }
    ; zero =
       (λ _ → ≈→≡ (𝕄₁.·-zeroˡ _ , 𝕄₂.·-zeroˡ _))
      , λ _ → ≈→≡ (𝕄₁.·-zeroʳ _ , 𝕄₂.·-zeroʳ _)
    }
  ; ∧-Semilattice = record
    { isBand = record
      { isSemigroup = record
        { isMagma = record
          { isEquivalence = isEquivalence
          ; ∙-cong = cong₂ _
          }
        ; assoc = λ _ _ _ → ≈→≡ (𝕄₁.∧-assoc _ _ _ , 𝕄₂.∧-assoc _ _ _)
        }
      ; idem = λ _ → ≈→≡ (𝕄₁.∧-idem _ , 𝕄₂.∧-idem _)
      }
    ; comm = λ _ _ → ≈→≡ (𝕄₁.∧-comm _ _ , 𝕄₂.∧-comm _ _)
    }
  ; ·-distrib-∧ =
     (λ _ _ _ → ≈→≡ (𝕄₁.·-distribˡ-∧ _ _ _ , 𝕄₂.·-distribˡ-∧ _ _ _))
    , λ _ _ _ → ≈→≡ (𝕄₁.·-distribʳ-∧ _ _ _ , 𝕄₂.·-distribʳ-∧ _ _ _)
  ; +-distrib-∧ =
     (λ _ _ _ → ≈→≡ (𝕄₁.+-distribˡ-∧ _ _ _ , 𝕄₂.+-distribˡ-∧ _ _ _))
    , λ _ _ _ → ≈→≡ (𝕄₁.+-distribʳ-∧ _ _ _ , 𝕄₂.+-distribʳ-∧ _ _ _)
  ; is-𝟘? = λ _ →
    Tools.Relation.map ≈→≡ ≡→≈
      (𝕄₁.is-𝟘? _ ×-dec 𝕄₂.is-𝟘? _)
  }
  where
  _⊗_ : Op₂ M₁ → Op₂ M₂ → Op₂ (M₁ × M₂)
  op₁ ⊗ op₂ = λ (p₁ , p₂) (q₁ , q₂) → op₁ p₁ q₁ , op₂ p₂ q₂

private
  module 𝕄 = Modality Product-modality
  module MP = Graded.Modality.Properties Product-modality

opaque

  -- A characterization lemma for the partial order

  ≤⇔ : p 𝕄.≤ q ⇔ (p .proj₁ 𝕄₁.≤ q .proj₁ × p .proj₂ 𝕄₂.≤ q .proj₂)
  ≤⇔ =
    (λ p≤q → cong proj₁ p≤q , cong proj₂ p≤q) ,
    (λ (p₁≤q₁ , p₂≤q₂) → cong₂ _,_ p₁≤q₁ p₂≤q₂)

------------------------------------------------------------------------
-- Well-behaved zero

opaque

  -- If 𝕄₁ and 𝕄₂ are non-trivial then 𝕄 does not have a well-behaved
  -- zero.

  ¬Product-has-well-behaved-zero :
    ¬ 𝕄₁.Trivial → ¬ 𝕄₂.Trivial →
    ¬ Has-well-behaved-zero _ Product-modality
  ¬Product-has-well-behaved-zero non-trivial₁ non-trivial₂ ok =
    let ≡𝟘 = begin
         (𝕄₁.𝟙 , 𝕄₂.𝟘) 𝕄.· (𝕄₁.𝟘 , 𝕄₂.𝟙) ≡⟨ ≈→≡ ((𝕄₁.·-zeroʳ _) , (𝕄₂.·-zeroˡ _)) ⟩
         (𝕄₁.𝟘 , 𝕄₂.𝟘)                     ≡⟨⟩
         𝕄.𝟘                                ∎
    in case OK.zero-product ≡𝟘 of λ where
         (inj₁ ≡𝟘) → non-trivial₁ (≡→≈ ≡𝟘 .proj₁)
         (inj₂ ≡𝟘) → non-trivial₂ (≡→≈ ≡𝟘 .proj₂)
    where
    module OK = Has-well-behaved-zero ok

opaque

  -- It is not the case that the product has a well-behaved zero if
  -- both 𝕄₁ and 𝕄₂ does.

  ¬Product-has-well-behaved-zero′ :
    Has-well-behaved-zero M₁ 𝕄₁ →
    Has-well-behaved-zero M₂ 𝕄₂ →
    ¬ Has-well-behaved-zero _ Product-modality
  ¬Product-has-well-behaved-zero′ ok₁ ok₂ =
    ¬Product-has-well-behaved-zero
      (Has-well-behaved-zero.non-trivial ok₁)
      (Has-well-behaved-zero.non-trivial ok₂)

opaque

  -- If the Product modality has a well-behaved zero then both 𝕄₁ and
  -- 𝕄₂ are either trivial or have a well-behaved zero.

  Product-well-behaved-zero-trivial⊎well-behaved-zero :
    Has-well-behaved-zero _ Product-modality →
    (𝕄₁.Trivial ⊎ Has-well-behaved-zero _ 𝕄₁) ×
    (𝕄₂.Trivial ⊎ Has-well-behaved-zero _ 𝕄₂)
  Product-well-behaved-zero-trivial⊎well-behaved-zero ok =
      (case 𝕄₁.is-𝟘? 𝕄₁.𝟙 of λ where
        (yes trivial) → inj₁ trivial
        (no non-trivial) → inj₂ (record
          { non-trivial = non-trivial
          ; zero-product = λ pq≡𝟘 →
              ⊎.map (proj₁ ∘→ ≡→≈) (proj₁ ∘→ ≡→≈)
                (zero-product (≈→≡ (pq≡𝟘 , 𝕄₂.·-zeroʳ 𝕄₂.𝟘)))
          ; +-positiveˡ = λ p+q≡𝟘 →
              ≡→≈ (+-positiveˡ (≈→≡ (p+q≡𝟘 , 𝕄₂.+-identityʳ 𝕄₂.𝟘))) .proj₁
          ; ∧-positiveˡ = λ p∧q≡𝟘 →
              ≡→≈ (∧-positiveˡ (≈→≡ (p∧q≡𝟘 , 𝕄₂.∧-idem 𝕄₂.𝟘))) .proj₁
          }))
    , (case 𝕄₂.is-𝟘? 𝕄₂.𝟙 of λ where
        (yes trivial) → inj₁ trivial
        (no non-trivial) → inj₂ (record
          { non-trivial = non-trivial
          ; zero-product = λ pq≡𝟘 →
              ⊎.map (proj₂ ∘→ ≡→≈) (proj₂ ∘→ ≡→≈)
                (zero-product (≈→≡ (𝕄₁.·-zeroʳ 𝕄₁.𝟘 , pq≡𝟘)))
          ; +-positiveˡ = λ p+q≡𝟘 →
              ≡→≈ (+-positiveˡ (≈→≡ (𝕄₁.+-identityʳ 𝕄₁.𝟘 , p+q≡𝟘))) .proj₂
          ; ∧-positiveˡ = λ p∧q≡𝟘 →
              ≡→≈ (∧-positiveˡ (≈→≡ (𝕄₁.∧-idem 𝕄₁.𝟘 , p∧q≡𝟘))) .proj₂
          }))
    where
    open Has-well-behaved-zero ok

------------------------------------------------------------------------
-- Has-ω

opaque

  -- If both modalities have ω then the product has ω.

  Product-has-ω :
    Has-omega _ 𝕄₁ → Has-omega _ 𝕄₂ →
    Has-omega _ Product-modality
  Product-has-ω ok₁ ok₂ = record
    { ω       = O₁.ω , O₂.ω
    ; ω≤𝟙     = ≈→≡ (O₁.ω≤𝟙 , O₂.ω≤𝟙)
    ; ω·+≤ω·ʳ = ≈→≡ (O₁.ω·+≤ω·ʳ , O₂.ω·+≤ω·ʳ)
    }
    where
    module O₁ = Has-omega ok₁
    module O₂ = Has-omega ok₂

------------------------------------------------------------------------
-- Nr-functions

opaque

  -- If both modalities have nr functions than so does the product

  Product-has-nr : Has-nr _ 𝕄₁ → Has-nr _ 𝕄₂ → Has-nr _ Product-modality
  Product-has-nr nr₁ nr₂ = record
    { nr = nr
    ; nr-monotone =
      λ z≤z′ s≤s′ n≤n′ →
        let z≤z₁ , z≤z₂ = ≡→≈ z≤z′
            s≤s₁ , s≤s₂ = ≡→≈ s≤s′
            n≤n₁ , n≤n₂ = ≡→≈ n≤n′
        in  ≈→≡ ((NR₁.nr-monotone z≤z₁ s≤s₁ n≤n₁)
                , NR₂.nr-monotone z≤z₂ s≤s₂ n≤n₂)
    ; nr-· = ≈→≡ (NR₁.nr-· , NR₂.nr-·)
    ; nr-+ = ≈→≡ (NR₁.nr-+ , NR₂.nr-+)
    ; nr-positive = λ ⦃ (ok) ⦄ nr≡𝟘 →
        let ok₁ , ok₂ = Product-well-behaved-zero-trivial⊎well-behaved-zero ok
            nr≡𝟘₁ , nr≡𝟘₂ = ≡→≈ nr≡𝟘
            z₁≡𝟘 , s₁≡𝟘 , n₁≡𝟘 = nr-positive₁ ok₁ nr≡𝟘₁
            z₂≡𝟘 , s₂≡𝟘 , n₂≡𝟘 = nr-positive₂ ok₂ nr≡𝟘₂
        in  ≈→≡ (z₁≡𝟘 , z₂≡𝟘) , ≈→≡ (s₁≡𝟘 , s₂≡𝟘) , ≈→≡ (n₁≡𝟘 , n₂≡𝟘)
    ; nr-zero = λ n≤𝟘 →
        let n≤𝟘₁ , n≤𝟘₂ = ≡→≈ n≤𝟘
        in  ≈→≡ (NR₁.nr-zero n≤𝟘₁ , NR₂.nr-zero n≤𝟘₂)
    ; nr-suc = ≈→≡ (NR₁.nr-suc , NR₂.nr-suc)
    }
    where
    module NR₁ = Has-nr nr₁
    module NR₂ = Has-nr nr₂

    nr : (_ _ _ _ _ : M₁ × M₂) → M₁ × M₂
    nr (p₁ , p₂) (r₁ , r₂) (z₁ , z₂) (s₁ , s₂) (n₁ , n₂) =
      NR₁.nr p₁ r₁ z₁ s₁ n₁ , NR₂.nr p₂ r₂ z₂ s₂ n₂

    nr-positive₁ :
      ∀ {p r z s n} →
      𝕄₁.Trivial ⊎ Has-well-behaved-zero _ 𝕄₁ →
      NR₁.nr p r z s n ≡ 𝕄₁.𝟘 →
      z ≡ 𝕄₁.𝟘 × s ≡ 𝕄₁.𝟘 × n ≡ 𝕄₁.𝟘
    nr-positive₁ (inj₁ trivial) _ =
        MP₁.≡-trivial trivial
      , MP₁.≡-trivial trivial
      , MP₁.≡-trivial trivial
    nr-positive₁ (inj₂ wb-𝟘) nr≡𝟘 =
      NR₁.nr-positive ⦃ wb-𝟘 ⦄ nr≡𝟘

    nr-positive₂ :
      ∀ {p r z s n} →
      𝕄₂.Trivial ⊎ Has-well-behaved-zero _ 𝕄₂ →
      NR₂.nr p r z s n ≡ 𝕄₂.𝟘 →
      z ≡ 𝕄₂.𝟘 × s ≡ 𝕄₂.𝟘 × n ≡ 𝕄₂.𝟘
    nr-positive₂ (inj₁ trivial) _ =
        MP₂.≡-trivial trivial
      , MP₂.≡-trivial trivial
      , MP₂.≡-trivial trivial
    nr-positive₂ (inj₂ wb-𝟘) nr≡𝟘 =
      NR₂.nr-positive ⦃ wb-𝟘 ⦄ nr≡𝟘

opaque
  unfolding Product-has-nr

  -- If both modalities have factoring nr functions than so does the
  -- product

  Product-is-factoring-nr :
    {has-nr₁ : Has-nr _ 𝕄₁}
    {has-nr₂ : Has-nr _ 𝕄₂} →
    Is-factoring-nr _ has-nr₁ →
    Is-factoring-nr _ has-nr₂ →
    Is-factoring-nr _ (Product-has-nr has-nr₁ has-nr₂)
  Product-is-factoring-nr factoring₁ factoring₂ = record
    { nr₂ = nr₂
    ; nr₂≢𝟘 = λ nr₂≡𝟘 → NR₁.nr₂≢𝟘 (≡→≈ nr₂≡𝟘 .proj₁)
    ; nr-factoring = ≈→≡ (NR₁.nr-factoring , NR₂.nr-factoring)
    }
    where
    module NR₁ = Is-factoring-nr factoring₁
    module NR₂ = Is-factoring-nr factoring₂

    nr₂ : Op₂ (M₁ × M₂)
    nr₂ (p₁ , p₂) (r₁ , r₂) =
      NR₁.nr₂ p₁ r₁ , NR₂.nr₂ p₂ r₂

opaque

  -- The sequence nrᵢ is given by the nrᵢ sequences of 𝕄₁ and 𝕄₂

  nrᵢ≡ : ∀ i → 𝕄.nrᵢ r z s i ≡
              (𝕄₁.nrᵢ (r .proj₁) (z .proj₁) (s .proj₁) i ,
               𝕄₂.nrᵢ (r .proj₂) (z .proj₂) (s .proj₂) i)
  nrᵢ≡ i = cong₂ _,_ (lemma₁ _ _ _ i) (lemma₂ _ _ _ i)
    where
    lemma₁ : ∀ r z s i → 𝕄.nrᵢ r z s i .proj₁ ≡ 𝕄₁.nrᵢ (r .proj₁) (z .proj₁) (s .proj₁) i
    lemma₁ _ _ _ 0                             = refl
    lemma₁ r z s (1+ i) rewrite lemma₁ r z s i = refl
    lemma₂ : ∀ r z s i → 𝕄.nrᵢ r z s i .proj₂ ≡ 𝕄₂.nrᵢ (r .proj₂) (z .proj₂) (s .proj₂) i
    lemma₂ _ _ _ 0                             = refl
    lemma₂ r z s (1+ i) rewrite lemma₂ r z s i = refl

------------------------------------------------------------------------
-- Greatest-lower-bounds

-- An alternative representation of Greatest lower bounds

Greatest-lower-bound′ : M₁ × M₂ → Sequence (M₁ × M₂) → Set (a₁ ⊔ a₂)
Greatest-lower-bound′ p pᵢ =
  𝕄₁.Greatest-lower-bound (p .proj₁) (proj₁ ∘→ pᵢ) ×
  𝕄₂.Greatest-lower-bound (p .proj₂) (proj₂ ∘→ pᵢ)

-- The alternative representation of GLB:s is equivalent to the main one

opaque

  GLB→GLB′ : 𝕄.Greatest-lower-bound p pᵢ → Greatest-lower-bound′ p pᵢ
  GLB→GLB′ {p} {pᵢ} (p≤ , p-GLB) =
      ((λ i → ≡→≈ (p≤ i) .proj₁)
    , λ q q≤ → ≡→≈ (p-GLB (q , p .proj₂) λ i → ≈→≡ ((q≤ i) , ≡→≈ (p≤ i) .proj₂)) .proj₁)
    , (λ i → ≡→≈ (p≤ i) .proj₂)
    , λ q q≤ → ≡→≈ (p-GLB (p .proj₁ , q) (λ i → ≈→≡ ((≡→≈ (p≤ i) .proj₁) , (q≤ i)))) .proj₂

opaque

  GLB′→GLB : Greatest-lower-bound′ p pᵢ → 𝕄.Greatest-lower-bound p pᵢ
  GLB′→GLB (p₁-GLB , p₂-GLB) =
      (λ i → ≈→≡ (p₁-GLB .proj₁ i , p₂-GLB .proj₁ i))
    , (λ q q≤ → ≈→≡ (p₁-GLB .proj₂ _ (λ i → ≡→≈ (q≤ i) .proj₁)
                  , p₂-GLB .proj₂ _ (λ i → ≡→≈ (q≤ i) .proj₂)))

opaque

  -- If 𝕄₁ and 𝕄₂ have well-behaved greatest lower bounds then so
  -- does the product modality

  Product-has-well-behaved-GLBs :
    Has-well-behaved-GLBs _ 𝕄₁ →
    Has-well-behaved-GLBs _ 𝕄₂ →
    Has-well-behaved-GLBs (M₁ × M₂) Product-modality
  Product-has-well-behaved-GLBs ok₁ ok₂ = record
    { +-GLBˡ = λ p-GLB → GLB′→GLB
         (OK₁.+-GLBˡ (GLB→GLB′ p-GLB .proj₁)
        , OK₂.+-GLBˡ (GLB→GLB′ p-GLB .proj₂))
    ; ·-GLBˡ = λ p-GLB → GLB′→GLB
         (OK₁.·-GLBˡ (GLB→GLB′ p-GLB .proj₁)
        , OK₂.·-GLBˡ (GLB→GLB′ p-GLB .proj₂))
    ; ·-GLBʳ = λ p-GLB → GLB′→GLB
         (OK₁.·-GLBʳ (GLB→GLB′ p-GLB .proj₁)
        , OK₂.·-GLBʳ (GLB→GLB′ p-GLB .proj₂))
    ; +nrᵢ-GLB = λ {p} {r} {z₁} {s₁} p-GLB q-GLB →
        let p-GLB₁ , p-GLB₂ = GLB→GLB′ p-GLB
            q-GLB₁ , q-GLB₂ = GLB→GLB′ q-GLB
            r₁ , r₁-GLB , ≤r₁ = OK₁.+nrᵢ-GLB (MP₁.GLB-congˡ (cong proj₁ ∘→ nrᵢ≡) p-GLB₁)
                                  (MP₁.GLB-congˡ (cong proj₁ ∘→ nrᵢ≡) q-GLB₁)
            r₂ , r₂-GLB , ≤r₂ = OK₂.+nrᵢ-GLB (MP₂.GLB-congˡ (cong proj₂ ∘→ nrᵢ≡) p-GLB₂)
                                  (MP₂.GLB-congˡ (cong proj₂ ∘→ nrᵢ≡) q-GLB₂)
        in  (r₁ , r₂)
          , GLB′→GLB (MP₁.GLB-congˡ (sym ∘→ cong proj₁ ∘→ nrᵢ≡) r₁-GLB ,
                      MP₂.GLB-congˡ (sym ∘→ cong proj₂ ∘→ nrᵢ≡) r₂-GLB)
          , ≈→≡ (≤r₁ , ≤r₂)
    }
    where
    module OK₁ = Has-well-behaved-GLBs ok₁
    module OK₂ = Has-well-behaved-GLBs ok₂

------------------------------------------------------------------------
-- Subtraction

-- An alternative representation of subtraction

_-_≡′_ : (p q r : M₁ × M₂) → Set (a₁ ⊔ a₂)
(p₁ , p₂) - (q₁ , q₂) ≡′ (r₁ , r₂) =
  p₁ MP₁.- q₁ ≡ r₁ × p₂ MP₂.- q₂ ≡ r₂

-- The alternative representation is equivalent to the main one


opaque

  -≡′→-≡ : p - q ≡′ r → p MP.- q ≡ r
  -≡′→-≡ (p-q≡r₁ , p-q≡r₂) =
      ≈→≡ (p-q≡r₁ .proj₁ , p-q≡r₂ .proj₁)
    , λ q p-q≤r → ≈→≡ ((p-q≡r₁ .proj₂ _ (≡→≈ p-q≤r .proj₁))
                     , (p-q≡r₂ .proj₂ _ (≡→≈ p-q≤r .proj₂)))

opaque

  -≡→-≡′ : p MP.- q ≡ r → p - q ≡′ r
  -≡→-≡′ (p-q≤r , r≤) =
    (≡→≈ p-q≤r .proj₁  , λ _ x → ≡→≈ (r≤ _ (≈→≡ (x , ≡→≈ p-q≤r .proj₂))) .proj₁) ,
    (≡→≈ p-q≤r .proj₂) , (λ _ x → ≡→≈ (r≤ _ (≈→≡ (≡→≈ p-q≤r .proj₁ , x))) .proj₂)

opaque

  -- If 𝕄₁ and 𝕄₂ support subtraction then so does the product

  Product-supports-subtraction :
    MP₁.Supports-subtraction →
    MP₂.Supports-subtraction →
    MP.Supports-subtraction
  Product-supports-subtraction ok₁ ok₂ p-q≤r =
    let p-q≤r₁ , p-q≤r₂ = ≡→≈ p-q≤r
        _ , p-q≡r₁ = ok₁ p-q≤r₁
        _ , p-q≡r₂ = ok₂ p-q≤r₂
    in  _ , (-≡′→-≡ (p-q≡r₁ , p-q≡r₂))
