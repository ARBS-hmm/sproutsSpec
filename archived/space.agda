module space where

open import core
open import split
open import Data.Bool using (Bool; true; false)
open import Relation.Nullary using (Dec; yes; no)
open import Data.Nat using (ℕ; zero; suc; _≟_; _+_)
open import Data.Nat.Properties using (+-identityʳ; +-identityˡ)
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.List.Properties
open import Data.List.Membership.Propositional
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Fin using (Fin; zero; suc; inject₁)
open import Data.Vec using (Vec; []; _∷_; _++_; map; init)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym;subst;cong)
open import Relation.Nullary.Decidable using (⌊_⌋)
open import Relation.Nullary.Negation using (¬_)
open import Data.List.Relation.Binary.Permutation.Propositional

data SpaceTy : Set where
  point  : SpaceTy
  atomic : SpaceTy
  joint  : SpaceTy

mutual
  record Child : Set where
    inductive
    field
      y    : Vertex
      n    : ℕ
      peri : Vec dart (suc n)
      bdry : path y y (suc n) peri
      ty   : SpaceTy
      sp   : Space ty bdry

  data Space : ∀ {x n peri} → SpaceTy → path x x n peri → Set where
    pointSpace : ∀ {x} → Space point (nil x)
    atomSpace  : ∀ {x n peri} (del : path x x n peri)
               → List Child → Space atomic del
{--    _+_via_ : (s1 : Space del1) -> Space del2 -> alpha -> 
	Space (del1 at x ++ alpha ++ del2 at y ++ alpha inv) 
      _*_via_ : (s1 : Space del1) -> Space del2 -> alpha -> 
	Space (glue del1 to del2 along alpha seam)

--}
{--data Space : ∀ {x n peri} → path x x n peri → Set where
  s0      : ∀ {x}
          → List (Σ Vertex (λ y → Σ ℕ (λ n → Σ (Vec dart n) (λ peri →
              Σ (path y y n peri) Space))))
          → Space (nil x)
  pointSp : (v : Vertex) → Space (nil v)
  join    : ∀ {x n peri} → (del : path x x (suc n) peri)
          → List (Σ Vertex (λ y → Σ ℕ (λ n → Σ (Vec dart n) (λ peri →
              Σ (path y y n peri) Space))))
          → Space del

-- same type as the lists above, just named
esp : Set
esp = Σ Vertex (λ y → Σ ℕ (λ n → Σ (Vec dart n) (λ peri →
          Σ (path y y n peri) Space)))
del : Set
del = Σ Vertex (λ x → Σ ℕ (λ n → Σ (Vec dart (suc n)) (λ peri →
        path x x (suc n) peri)))

data sG : del -> esp -> esp -> Set where
--  _prod_via_ : (alpha : path ...) -> 
--  alpha in del1 and del2 but not in del 
--  -> s1 prod s2 via alpha
-- _sum_via_ : (alpha : path x y) 
-- x in del1 y in del2 
-- alpha not in del1 and del2 but in del
-- -> s1 sum s2 via alpha
--  _nest_via_ : (alpha : path ...) -> 
--  alpha not in any of del del1 del2

data Move : List esp → List esp → Set where
  into : ∀ {x n} {peri : Vec dart (suc n)} {del : path x x (suc n) peri}
           {old moved rest xs : List esp}
-- force moved and choose move -> force ++ chose 
-- only when s and t are in same del
       → xs ↭ ((x , suc n , peri , del , join del old) ∷ (moved Data.List.++ rest))
       → Move xs ((x , suc n , peri , del , join del (old Data.List.++ moved)) ∷ rest)

data transform : del -> esp -> esp -> Set where

--}
