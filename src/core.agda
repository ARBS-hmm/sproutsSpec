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

data path : (head curr : Vertex) -> (len : ℕ) -> List dart -> Set where
  nil  : (x : Vertex) -> path x x 0 []
  cons : ∀ {x y z n es} (e : Edge y z) -> path x y n es -> path x z (suc n) (mkDart e ∷ es)

-- darts in normal form: an atom, or the inverse of an atom
data normal : dart → Set where
  atomD : ∀ {x y} → normal (mkDart (mkEdge x y))
  dualD : ∀ {x y} → normal (mkDart (inv (mkEdge x y)))

postulate _edgeEq_ : ∀ {u v} (a b : Edge u v) → Dec (a ≡ b)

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
  r1 : ∀ {x y} -> Edge x y -> Rot x
  r2 : ∀ {x y z} -> Edge x y -> Edge x z -> Rot x
  r3 : ∀ {x y z w} ->  Edge x y -> Edge x z -> Edge x w -> Rot x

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

α : dart → dart
α (mkDart (mkEdge u v)) = mkDart (inv (mkEdge u v))
α (mkDart (inv e))      = mkDart e

α-invol : ∀ d → normal d → α (α d) ≡ d
α-invol _ atomD = refl
α-invol _ dualD = refl

{--
-- old attempt ig #########################333
--
data rotMap : ∀ {n} -> (m : ℕ) -> (dom : Vec Vertex n) -> (indexMap : Vec dart m) -> (rot : Vec dart m) -> Set where
  nil : ∀ {n} {vs : Vec Vertex n} -> rotMap 0 vs [] []
  cons : ∀ {n len} {vs : Vec Vertex n} {index rot : Vec dart len} ->
    (key value : dart) -> rotMap len vs index rot ->
      rotMap (suc len) vs (key ∷ index) (value ∷ rot)

data member : ∀ {n len} {dom : Vec Vertex n} {indexMap rot : Vec dart len } ->
    (key value : dart) -> rotMap len dom indexMap rot -> Set where
  here : ∀ {k v len n} {dom : Vec Vertex n} {index rot : Vec dart len} {rmap : rotMap len dom index rot} -> member k v (cons k v rmap)
  step : ∀ {k v x y len n} {dom : Vec Vertex n} {indexMap rot : Vec dart len}
    {rmap : rotMap len dom indexMap rot} ->
    member k v rmap -> member k v (cons x y rmap)

data spaceMap {n len} {dom : Vec Vertex n} {ix rot : Vec dart len}
              (rmap : rotMap len dom ix rot)
              : ∀ {m} -> Vec dart m -> Vec dart m -> Set where
  nil      : spaceMap rmap [] []
  consAtom : ∀ {m u w val} {k : Edge u w} {keys vals : Vec dart m} ->
             atomEdge k ->
             member (mkDart (inv k)) val rmap ->
             spaceMap rmap keys vals ->
             spaceMap rmap (mkDart k ∷ keys) (val ∷ vals)
  consDual : ∀ {m u w val} {k : Edge u w} {keys vals : Vec dart m} ->
             dualEdge k ->
             member (mkDart k) val rmap ->
             spaceMap rmap keys vals ->
             spaceMap rmap (mkDart (inv k) ∷ keys) (val ∷ vals)

-- ########### Note : Nimbers and Nim heaps


σ : ∀ {n m} {dom : Vec Vertex n} {ix rot : Vec dart m}
  → rotMap m dom ix rot → dart → dart
σ (cons k v r) d with k dartEq d
... | yes _ = v
... | no  _ = σ r d
σ nil d = d


-- stands in for "rotMap keys are unique" until cons carries a freshness proof
postulate
  member-unique : ∀ {n m} {dom : Vec Vertex n} {ix rot : Vec dart m}
                    {rmap : rotMap m dom ix rot} {k v w : dart}
                → member k v rmap → member k w rmap → v ≡ w

member→σ : ∀ {n m} {dom : Vec Vertex n} {ix rot : Vec dart m}
         → (rmap : rotMap m dom ix rot) → (k v : dart)
         → member k v rmap → σ rmap k ≡ v
member→σ nil _ _ ()
member→σ (cons k v _) .k .v here with k dartEq k
... | yes refl = refl
... | no  p    = ⊥-elim (p refl)
member→σ (cons x y r) k v (step m) with x dartEq k
... | yes refl = member-unique here (step m)
... | no  _    = member→σ r k v m
--}
