module split where

open import core
open import Data.Nat using (ℕ; zero; suc; _≟_; _+_)
open import Data.List using (List; []; _∷_; _++_)
open import Data.Fin using (Fin; zero; suc)
open import Data.Vec using (Vec; []; _∷_; _++_)
open import Data.List.Properties
open import Data.Nat.Properties using (+-identityʳ; +-identityˡ)

data path : (head curr : Vertex) -> (len : ℕ) -> List dart -> Set where

  nil  : (x : Vertex) -> path x x 0 []
  cons : ∀ {x y z n} {es : List dart} -> (e : Edge y z) -> path x y n es -> path x z (suc n) (mkDart e ∷ es)

data chain : ∀ {x y n rho} -> path x y n rho -> Vec Vertex (suc n) -> Set where
  self : ∀ {x} -> chain (nil x) (x ∷ [])
  suc : ∀ {x y u n rs xs} {e : Edge x y} {rho : path u x n rs} ->
    chain rho xs ->
    chain (cons e rho) (y ∷ xs)

data cycle : ∀ {n vs xs} {x : Vertex} -> (p : path x x (suc n) xs) ->
  chain p vs -> Set where
  loops : ∀ {n xs ref vs} {p : path ref ref (suc n) xs} ->
    (c : chain p vs) ->
    cycle p c

pathAppend : ∀ {x y z m n xs ys}
           → path x y m xs → path y z n ys
           → path x z (n + m) (ys Data.List.++ xs)
pathAppend p1 (nil _)     = p1
pathAppend p1 (cons e p2) = cons e (pathAppend p1 p2)

rotate : ∀ {n x xs ys rho first}-> (base : Vertex) ->  
  (p : path x x (suc n) (first ∷ xs)) -> {c : chain p rho} ->
  cycle p c ->
  path base base (suc n) (xs Data.List.++ (first ∷ []))
rotate = ?
