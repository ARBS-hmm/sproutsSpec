module core where

open import Data.Nat using (ℕ; zero; suc)
open import Data.Bool using (Bool;true;false)
open import Data.List using (List; []; _∷_)
open import Data.Product using (Σ; _,_)
open import Data.Fin using (Fin; zero; suc)
open import Data.Vec using (Vec; []; _∷_; lookup; map; tabulate)
open import Function using (id)

open import Relation.Binary.PropositionalEquality using (_≡_)
open import Relation.Nullary using (Dec; yes; no)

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

data Space : (vs : List Vertex) -> (cmap : dart -> dart) -> 
  (e : List Vertex) -> (delta : List Vertex) ->
  Set where
  s0 : ∀ {map} (vs : List Vertex) -> Space vs map vs []

data rotMap : ∀ {n} -> (m : ℕ) -> (dom : Vec Vertex n) -> (indexMap : Vec dart m) -> (rot : Vec dart m) -> Set where
  nil : ∀ {n} {vs : Vec Vertex n} -> rotMap 0 vs [] [] -- note: denote to dartSet to dartSet id transform 
  cons : ∀ {n len} {vs : Vec Vertex n} {index rot : Vec dart len} -> 
    (key value : dart) -> rotMap len vs index rot -> 
      rotMap (suc len) vs (key ∷ index) (value ∷ rot)

data member : ∀ {n len} {dom : Vec Vertex n} {indexMap rot : Vec dart len } -> 
    (key value : dart) -> rotMap len dom indexMap rot -> Set where
  here : ∀ {k v len n} {dom : Vec Vertex n} {index rot : Vec dart len} {rmap : rotMap len dom index rot}-> member k v (cons k v rmap)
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

  -- consDual: same shape, key mkDart (inv k), lookup mkDart k
  {--cons : ∀ { x y m n rs r i rmap imap} {dom : Vec Vertex n} {indexMap : Vec dart m} {e : Edge x y} -> 
    rotMap dom (i ∷ indexMap) (r ∷ rmap) -> 
      spaceMap dom indexMap rs
      --}

v1   : Vertex
v1   = mkVertex (free 1)

v2 : Vertex
v2 = mkVertex (free 2)

v3   : Vertex
v3 = mkVertex (free 3)

v4   : Vertex
v4 = mkVertex (free 4)

e12 : Edge v1 v2
e12 = mkEdge v1 v2

e23 : Edge v2 v3
e23 = mkEdge v2 v3

e34 : Edge v3 v4
e34 = mkEdge v3 v4

e41 : Edge v4 v1
e41 = mkEdge v4 v1

c : path v1 v4 3 ((mkDart e34) ∷ (mkDart e23) ∷ (mkDart e12) ∷ [])
c = cons e34 (cons e23 (cons e12 (nil v1)))
