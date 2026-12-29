module core where

open import Data.Nat using (ℕ; zero; suc; _≟_)
open import Data.List using (List; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (Dec; yes; no)

Vertex : Set
Vertex = ℕ

data Edge : Vertex → Vertex → Set where
  fwd : (e : ℕ) (u v : Vertex) → Edge u v
  bwd : (e : ℕ) (u v : Vertex) → Edge v u

flip : ∀ {u v} → Edge u v → Edge v u
flip (fwd e u v) = bwd e u v
flip (bwd e u v) = fwd e u v

flip-flip : ∀ {u v} (d : Edge u v) → flip (flip d) ≡ d
flip-flip (fwd _ _ _) = refl
flip-flip (bwd _ _ _) = refl

data dart : Set where
  mkDart : ∀ {u v} → Edge u v → dart

_vertexEq_ : (a b : Vertex) → Dec (a ≡ b)
_vertexEq_ = _≟_

_dartEq_ : (a b : dart) → Dec (a ≡ b)
mkDart (fwd e u v) dartEq mkDart (fwd e' u' v') with e ≟ e' | u ≟ u' | v ≟ v'
... | yes refl | yes refl | yes refl = yes refl
... | no p | _    | _    = no (λ { refl → p refl })
... | _    | no p | _    = no (λ { refl → p refl })
... | _    | _    | no p = no (λ { refl → p refl })
mkDart (bwd e u v) dartEq mkDart (bwd e' u' v') with e ≟ e' | u ≟ u' | v ≟ v'
... | yes refl | yes refl | yes refl = yes refl
... | no p | _    | _    = no (λ { refl → p refl })
... | _    | no p | _    = no (λ { refl → p refl })
... | _    | _    | no p = no (λ { refl → p refl })
mkDart (fwd _ _ _) dartEq mkDart (bwd _ _ _) = no (λ ())
mkDart (bwd _ _ _) dartEq mkDart (fwd _ _ _) = no (λ ())

data Rot (v : Vertex) : Set where
  r0 : Rot v
  r1 : ∀ {x} → Edge v x → Rot v
  r2 : ∀ {x y} → Edge v x → Edge v y → Rot v
  r3 : ∀ {x y z} → Edge v x → Edge v y → Edge v z → Rot v

data rotMap : ℕ → Set where
  nil  : rotMap 0
  cons : ∀ {n} (center : Vertex) → Rot center →
    rotMap n → rotMap (suc n)

outs : ∀ {v} → Rot v → List dart
outs r0         = []
outs (r1 a)     = mkDart a ∷ []
outs (r2 a b)   = mkDart a ∷ mkDart b ∷ []
outs (r3 a b c) = mkDart a ∷ mkDart b ∷ mkDart c ∷ []

headOr : dart → List dart → dart
headOr z []      = z
headOr z (x ∷ _) = x

after : dart → dart → List dart → Maybe dart
after first d []       = nothing
after first d (x ∷ xs) with x dartEq d
... | yes _ = just (headOr first xs)
... | no  _ = after first d xs

next : List dart → dart → Maybe dart
next []       d = nothing
next (x ∷ xs) d = after x d (x ∷ xs)

sigma : ∀ {n} → rotMap n → dart → dart
sigma nil d = d
sigma (cons _ rot rs) d with next (outs rot) d
... | just d' = d'
... | nothing = sigma rs d

alpha : dart → dart
alpha (mkDart e) = mkDart (flip e)

phi : ∀ {n} → rotMap n → dart → dart
phi G d = sigma G (alpha d)
