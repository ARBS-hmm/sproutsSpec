module epsilon where

open import core
open import space
open import Data.Maybe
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
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst; cong)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.List using (List; _∷_; [])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Relation.Binary.PropositionalEquality using (refl)

remove : ∀ {A : Set} {x : A} -> (xs : List A) -> x ∈ xs -> List A
remove (x ∷ ys) (here refl) = ys
remove (y ∷ ys) (there p)   = y ∷ remove ys p

epMap : {n : ℕ} -> (r : rotMap n) -> Set
epMap r = List (spaceTy r inner × List (spaceTy r root))

data ord : Set where
  hashed : ord
  rotated : ord
  neg : ord

data epsilon {n : ℕ} (r : rotMap n) (hash : epMap r): forall {m : orientation} 
  -> (spaceTy r m) -> (List (spaceTy r root)) -> ord
  -> Set where
  hashed : ∀ {k ks} -> (k , ks) ∈ hash -> epsilon r hash k ks hashed
  rotated : forall {m idx rot} {k k' : spaceTy r m} {ks : List (spaceTy r root)}
        -> rotate r idx rot k k'
        -> (epsilon r hash k ks hashed)
        -> (epsilon r hash k' ks rotated)
  negativeHash : forall {ks : List (spaceTy r root)} {p aroot : spaceTy r root} -> 
    epsilon r hash p ks hashed ->
    (pos : aroot ∈ ks) -> epsilon r hash aroot (remove ks pos) neg
  negativeRot : forall {ks : List (spaceTy r root)} {p aroot : spaceTy r root} -> 
    epsilon r hash p ks rotated ->
    (pos : aroot ∈ ks) -> epsilon r hash aroot (remove ks pos) neg
