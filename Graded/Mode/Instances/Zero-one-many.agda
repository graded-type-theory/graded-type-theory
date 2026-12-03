------------------------------------------------------------------------
-- Properties related to mode instances and the modality Zero-one-many.
------------------------------------------------------------------------

open import Tools.Bool

module Graded.Mode.Instances.Zero-one-many
  -- Should 𝟙 be below 𝟘?
  (𝟙≤𝟘 : Bool)
  where

open import Graded.Modality.Instances.Zero-one-many 𝟙≤𝟘
open import Graded.Modality.Properties zero-one-many-modality
open import Graded.Mode

open import Tools.Empty
open import Tools.Function
open import Tools.PropositionalEquality
import Tools.Reasoning.PropositionalEquality

opaque

  -- There is no mode instance for Zero-one-many with identity functions
  -- as translation functions.

  ¬Zero-one-many-isMode :
    (𝐌 : IsMode Zero-one-many zero-one-many-modality) →
    (∀ p → IsMode.⌞_⌟ 𝐌 p ≡ p) →
    ⊥
  ¬Zero-one-many-isMode 𝐌 ⌞⌟-id =
    let ⌞ω⌟≤⌞𝟙⌟ = let open ≤ᵐ-reasoning in begin
          ⌞ ω ⌟ ≤⟨ ⌞⌟-monotone refl ⟩
          ⌞ 𝟙 ⌟ ≡⟨ ⌞𝟙⌟ ⟩
          𝟙ᵐ    ∎
        open Tools.Reasoning.PropositionalEquality
        ω≡𝟙 = begin
          ω     ≡˘⟨ ⌞⌟-id ω ⟩
          ⌞ ω ⌟ ≡⟨ ≤ᵐ-𝟙ᵐ→ ⌞ω⌟≤⌞𝟙⌟ ⟩
          𝟙ᵐ    ≡˘⟨ ⌞𝟙⌟ ⟩
          ⌞ 𝟙 ⌟ ≡⟨ ⌞⌟-id 𝟙 ⟩
          𝟙     ∎
    in  case ω≡𝟙 of λ ()
    where
    open IsMode 𝐌
