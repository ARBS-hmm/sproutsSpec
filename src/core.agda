module core where

open import Data.Nat using (ℕ; zero; suc; _≟_)
open import Data.List using (List; []; _∷_)
open import Data.Fin using (Fin; zero; suc)
open import Data.Vec using (Vec; []; _∷_)

open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (Dec; yes; no)
open import Data.Empty using (⊥-elim)

data boundedVertex : Fin 4 -> Set where
  free   : ℕ -> boundedVertex zero
  linked : ℕ -> boundedVertex (suc zero)
  edge   : ℕ -> boundedVertex (suc (suc zero))
  dead   : ℕ -> boundedVertex (suc (suc (suc zero)))

data Vertex : Set where
  mkVertex : ∀ {n} -> boundedVertex n -> Vertex

data Edge : Vertex -> Vertex -> Set where
  mkEdge : (u v : Vertex) -> Edge u v
  inv    : ∀ {u v : Vertex} -> Edge u v -> Edge v u

data atomEdge : ∀ {x y} -> Edge x y -> Set where
  atom : ∀ {x y} -> atomEdge (mkEdge x y)

data dualEdge : ∀ {x y} -> Edge x y -> Set where
  dual : ∀ {x y} -> dualEdge (inv (mkEdge x y))

data dart : Set where
  mkDart  : ∀ {u v} -> Edge u v -> dart
-- darts in normal form: an atom, or the inverse of an atom

data normal : dart → Set where
  atomD : ∀ {x y} → normal (mkDart (mkEdge x y))
  dualD : ∀ {x y} → normal (mkDart (inv (mkEdge x y)))

normEq : ∀ {d} → Dec (normal d ≡ normal d)
normEq = yes refl

_edgeEq_ : ∀ {u v} (a b : Edge u v) → Dec (a ≡ b)
_edgeEq_ (mkEdge _ _) (mkEdge _ _) = yes refl
_edgeEq_ (mkEdge _ _) (inv _)      = no (λ ())
_edgeEq_ (inv _)      (mkEdge _ _) = no (λ ())
_edgeEq_ (inv a)      (inv b) with a edgeEq b
... | yes refl = yes refl
... | no  p    = no (λ { refl → p refl })

_vertexEq_ : (a b : Vertex) → Dec (a ≡ b)
_vertexEq_ (mkVertex (free x))   (mkVertex (free y))   with x ≟ y
... | yes refl = yes refl
... | no  p    = no (λ { refl → p refl })
_vertexEq_ (mkVertex (linked x)) (mkVertex (linked y)) with x ≟ y
... | yes refl = yes refl
... | no  p    = no (λ { refl → p refl })
_vertexEq_ (mkVertex (edge x))   (mkVertex (edge y))   with x ≟ y
... | yes refl = yes refl
... | no  p    = no (λ { refl → p refl })
_vertexEq_ (mkVertex (dead x))   (mkVertex (dead y))   with x ≟ y
... | yes refl = yes refl
... | no  p    = no (λ { refl → p refl })
_vertexEq_ (mkVertex (free _))   (mkVertex (linked _)) = no (λ ())
_vertexEq_ (mkVertex (free _))   (mkVertex (edge _))   = no (λ ())
_vertexEq_ (mkVertex (free _))   (mkVertex (dead _))   = no (λ ())
_vertexEq_ (mkVertex (linked _)) (mkVertex (free _))   = no (λ ())
_vertexEq_ (mkVertex (linked _)) (mkVertex (edge _))   = no (λ ())
_vertexEq_ (mkVertex (linked _)) (mkVertex (dead _))   = no (λ ())
_vertexEq_ (mkVertex (edge _))   (mkVertex (free _))   = no (λ ())
_vertexEq_ (mkVertex (edge _))   (mkVertex (linked _)) = no (λ ())
_vertexEq_ (mkVertex (edge _))   (mkVertex (dead _))   = no (λ ())
_vertexEq_ (mkVertex (dead _))   (mkVertex (free _))   = no (λ ())
_vertexEq_ (mkVertex (dead _))   (mkVertex (linked _)) = no (λ ())
_vertexEq_ (mkVertex (dead _))   (mkVertex (edge _))   = no (λ ())

_dartEq_ : (a b : dart) → Dec (a ≡ b)
_dartEq_ (mkDart {u₁} {v₁} e₁) (mkDart {u₂} {v₂} e₂)
  with u₁ vertexEq u₂ | v₁ vertexEq v₂
... | no p    | _       = no (λ { refl → p refl })
... | yes _   | no p    = no (λ { refl → p refl })
... | yes refl | yes refl with e₁ edgeEq e₂
...   | yes refl = yes refl
...   | no  p    = no (λ { refl → p refl })

data Rot : Vertex -> Set where
-- #NOTE : later : normalize each edge converting it to dart
  r0 : ∀ {v} -> Rot v
  r1 : ∀ {x y} -> (e : Edge x y) -> 
    {p : normal (mkDart e)} ->
      Rot x
  r2 : ∀ {x y z} -> (e1 : Edge x y) -> (e2 : Edge x z) -> 
    {p1 : normal (mkDart e1)} -> {p2 : normal (mkDart e2)} ->
      Rot x
  r3 : ∀ {x y z w} ->  
    (e1 : Edge x y) -> (e2 : Edge x z) -> (e3 : Edge x w) -> 
    {p1 : normal (mkDart e1)} -> {p2 : normal (mkDart e2)} -> {p3 : normal (mkDart e3)} ->
      Rot x

data rotMap : ℕ -> Set where
  nil : rotMap 0
  cons : ∀ {n} -> (center : Vertex) -> (rot : Rot center) -> 
    rotMap n -> rotMap (suc n) 

sigma : ∀ {n} -> rotMap n -> dart -> dart
sigma nil d = d
sigma (cons center r0 rs) d = sigma rs d
sigma (cons center (r1 e₁) rs) d with mkDart e₁ dartEq d
... | yes _ = mkDart e₁
... | no  _ = sigma rs d
sigma (cons center (r2 e₁ e₂) rs) d
  with mkDart e₁ dartEq d | mkDart e₂ dartEq d
... | yes _ | _     = mkDart e₂
... | no  _ | yes _ = mkDart e₁
... | no  _ | no  _ = sigma rs d
sigma (cons center (r3 e₁ e₂ e₃) rs) d
  with mkDart e₁ dartEq d | mkDart e₂ dartEq d | mkDart e₃ dartEq d
... | yes _ | _     | _     = mkDart e₂
... | no  _ | yes _ | _     = mkDart e₃
... | no  _ | no  _ | yes _ = mkDart e₁
... | no  _ | no  _ | no  _ = sigma rs d

alpha : dart -> dart
alpha (mkDart (inv x)) = mkDart x
alpha (mkDart x) = mkDart (inv x)
