------------------------------------------------------------------------
-- Pairs of modes are themselves modes.
------------------------------------------------------------------------

open import Graded.Modality
open import Graded.Mode
open import Tools.Relation as R

module Graded.Mode.Instances.Product
  {a₁ a₂ b₁ b₂} {M₁ : Set a₁} {M₂ : Set a₂}
  {Mode₁ : Set b₁} {Mode₂ : Set b₂}
  {𝕄₁ : Modality M₁} {𝕄₂ : Modality M₂}
  (𝐌₁ : IsMode Mode₁ 𝕄₁) (𝐌₂ : IsMode Mode₂ 𝕄₂)
  -- The mode structures are assumed to be non-trivial
  (¬trivial₁ : ¬ IsMode.Trivialᵐ 𝐌₁)
  (¬trivial₂ : ¬ IsMode.Trivialᵐ 𝐌₂)
  where

open import Graded.Modality.Instances.Product 𝕄₁ 𝕄₂

open import Tools.Empty
open import Tools.Function
open import Tools.Level
open import Tools.Product as Σ
open import Tools.PropositionalEquality

private
  module 𝐌₁ = IsMode 𝐌₁
  module 𝐌₂ = IsMode 𝐌₂

private variable
  m m′ : Mode₁ × Mode₂
  m₁ : Mode₁
  m₂ : Mode₂

------------------------------------------------------------------------
-- The mode structure

-- An alternative representation of equality for the modality

_≈ᵐ_ : (m₁ m₂ : Mode₁ × Mode₂) → Set (b₁ ⊔ b₂)
m₁ ≈ᵐ m₂ = m₁ .proj₁ ≡ m₂ .proj₁ × m₁ .proj₂ ≡ m₂ .proj₂

-- The alternative equality is equivalent to propositional equality

opaque

  ≈ᵐ→≡ : m ≈ᵐ m′ → m ≡ m′
  ≈ᵐ→≡ (refl , refl) = refl

opaque

  ≡→≈ᵐ : m ≡ m′ → m ≈ᵐ m′
  ≡→≈ᵐ refl = refl , refl


Product-isMode : IsMode (Mode₁ × Mode₂) Product-modality
Product-isMode = record
   { _·ᵐ_ = λ (m₁ , m₂) (m₁′ , m₂′) → (m₁ 𝐌₁.·ᵐ m₁′) , (m₂ 𝐌₂.·ᵐ m₂′)
   ; 𝟘ᵐ = 𝐌₁.𝟘ᵐ , 𝐌₂.𝟘ᵐ
   ; 𝟙ᵐ = 𝐌₁.𝟙ᵐ , 𝐌₂.𝟙ᵐ
   ; ⌞_⌟ = Σ.map 𝐌₁.⌞_⌟ 𝐌₂.⌞_⌟
   ; ⌜_⌝ = Σ.map 𝐌₁.⌜_⌝ 𝐌₂.⌜_⌝
   ; ·ᵐ-IdempotentCommutativeMonoid = record
     { isCommutativeMonoid = record
       { isMonoid = record
         { isSemigroup = record
           { isMagma = record
             { isEquivalence = isEquivalence
             ; ∙-cong = cong₂ _
             }
           ; assoc = λ _ _ _ → ≈ᵐ→≡ (𝐌₁.·ᵐ-assoc _ _ _ , 𝐌₂.·ᵐ-assoc _ _ _)
           }
         ; identity =
            (λ _ → ≈ᵐ→≡ (𝐌₁.·ᵐ-identityˡ _ , 𝐌₂.·ᵐ-identityˡ _))
           , λ _ → ≈ᵐ→≡ (𝐌₁.·ᵐ-identityʳ _ , 𝐌₂.·ᵐ-identityʳ _)
         }
       ; comm = λ _ _ → ≈ᵐ→≡ (𝐌₁.·ᵐ-comm _ _ , 𝐌₂.·ᵐ-comm _ _)
       }
     ; idem = λ _ → ≈ᵐ→≡ (𝐌₁.·ᵐ-idem _ , 𝐌₂.·ᵐ-idem _)
     }
   ; ·ᵐ-zero =
       (λ _ → ≈ᵐ→≡ (𝐌₁.·ᵐ-zeroˡ _ , 𝐌₂.·ᵐ-zeroˡ _))
      , λ _ → ≈ᵐ→≡ (𝐌₁.·ᵐ-zeroʳ _ , 𝐌₂.·ᵐ-zeroʳ _)
   ; ⌞⌜⌝⌟ = λ _ → ≈ᵐ→≡ (𝐌₁.⌞⌜⌝⌟ _ , 𝐌₂.⌞⌜⌝⌟ _)
   ; ⌜·ᵐ⌝ = λ _ → cong₂ _,_ (𝐌₁.⌜·ᵐ⌝ _) (𝐌₂.⌜·ᵐ⌝ _)
   ; ⌞⌟·ᵐ = cong₂ _,_ 𝐌₁.⌞⌟·ᵐ 𝐌₂.⌞⌟·ᵐ
   ; ·⌜⌞⌟⌝ = cong₂ _,_ 𝐌₁.·⌜⌞⌟⌝ 𝐌₂.·⌜⌞⌟⌝
   ; ⌜⌞⌟⌝· = cong₂ _,_ 𝐌₁.⌜⌞⌟⌝· 𝐌₂.⌜⌞⌟⌝·
   ; ≤⌜⌝· = λ p≤q q≤mq → cong₂ _,_ (𝐌₁.≤⌜⌝· (≡→≈ p≤q .proj₁) (≡→≈ q≤mq .proj₁))
                           (𝐌₂.≤⌜⌝· (≡→≈ p≤q .proj₂) (≡→≈ q≤mq .proj₂))
   ; is-𝟘ᵐ? = λ _ → R.map ≈ᵐ→≡ ≡→≈ᵐ
                (𝐌₁.is-𝟘ᵐ? _ ×-dec 𝐌₂.is-𝟘ᵐ? _)
   ; ⌜𝟘ᵐ⌝ = λ _ → cong₂ _,_ (𝐌₁.⌜𝟘ᵐ⌝ ¬trivial₁) (𝐌₂.⌜𝟘ᵐ⌝ ¬trivial₂)
   ; ⌞+⌟-decreasingˡ = cong₂ _,_ 𝐌₁.⌞+⌟-decreasingˡ 𝐌₂.⌞+⌟-decreasingˡ
   ; ⌞∧⌟-decreasingˡ = cong₂ _,_ 𝐌₁.⌞∧⌟-decreasingˡ 𝐌₂.⌞∧⌟-decreasingˡ
   }


opaque
  unfolding Product-has-nr

  -- If both modes structures support nr functions then so does the
  -- product.

  Product-supports-nr :
    ⦃ has-nr₁ : Has-nr M₁ 𝕄₁ ⦄ →
    ⦃ has-nr₂ : Has-nr M₂ 𝕄₂ ⦄ →
    Mode-supports-nr Mode₁ 𝕄₁ 𝐌₁ →
    Mode-supports-nr Mode₂ 𝕄₂ 𝐌₂ →
    Mode-supports-nr _ _ ⦃ Product-has-nr has-nr₁ has-nr₂ ⦄ Product-isMode
  Product-supports-nr ok₁ ok₂ = record
    { ⌜⌝-·-nr =
        cong₂ _,_ OK₁.⌜⌝-·-nr OK₂.⌜⌝-·-nr
    ; ⌞nr⌟-decreasing₁ =
        cong₂ _,_ OK₁.⌞nr⌟-decreasing₁ OK₂.⌞nr⌟-decreasing₁
    ; ⌞nr⌟-decreasing₃ =
        cong₂ _,_ OK₁.⌞nr⌟-decreasing₃ OK₂.⌞nr⌟-decreasing₃
    }
    where
    module OK₁ = Mode-supports-nr ok₁
    module OK₂ = Mode-supports-nr ok₂
