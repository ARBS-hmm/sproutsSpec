module pathConcrete where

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
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym;subst;cong)
open import Relation.Nullary.Decidable using (⌊_⌋)
open import Relation.Nullary.Negation using (¬_)
open import Data.Vec.Relation.Unary.All using (All; []; _∷_)


v0 v1 v2 v3 v4 v5 v6 v7 v8 : Vertex
v0 = mkVertex (free 0)
v1 = mkVertex (free 1)
v2 = mkVertex (free 2)
v3 = mkVertex (free 3)
v4 = mkVertex (free 4)
v5 = mkVertex (free 5)
v6 = mkVertex (free 6)
v7 = mkVertex (free 7)
v8 = mkVertex (free 8)

graphRot : rotMap 9
graphRot =
  cons v0 (r2 (mkEdge v0 v1) (mkEdge v0 v2) {atomD} {atomD})
  (cons v1 (r3 (mkEdge v1 v4) (mkEdge v1 v2) (inv (mkEdge v0 v1)) {atomD} {atomD} {dualD})
  (cons v2 (r3 (inv (mkEdge v0 v2)) (inv (mkEdge v1 v2)) (mkEdge v2 v3) {dualD} {dualD} {atomD})
  (cons v3 (r2 (inv (mkEdge v2 v3)) (mkEdge v3 v4) {dualD} {atomD})
  (cons v4 (r3 (inv (mkEdge v1 v4)) (mkEdge v4 v5) (inv (mkEdge v3 v4)) {dualD} {atomD} {dualD})
  (cons v5 (r1 (inv (mkEdge v4 v5)) {dualD})
  (cons v6 (r1 (mkEdge v6 v7) {atomD})
  (cons v7 (r2 (inv (mkEdge v6 v7)) (mkEdge v7 v8) {dualD} {atomD})
  (cons v8 (r1 (inv (mkEdge v7 v8)) {dualD})
  nil))))))))

nonSection : path v0 v0 5
nonSection =
  (cons (mkEdge v0 v1)
  (cons (mkEdge v1 v4)
  (cons (inv (mkEdge v3 v4))
  (cons (inv (mkEdge v2 v3))
  (cons (mkEdge v2 v0)
  (nil v0))))))

nonSectionNotSection : sectionParse (sigma graphRot) nonSection ≡ nothing
nonSectionNotSection = refl

-- (0, 1, 2, 0)
p0120 : path v0 v0 3
p0120 =
  (cons (mkEdge v0 v1)
  (cons (mkEdge v1 v2)
  (cons (inv (mkEdge v0 v2))
  (nil v0))))

-- (0, 2, 1, 0)
p0210 : path v0 v0 3
p0210 =
  (cons (mkEdge v0 v2)
  (cons (inv (mkEdge v1 v2))
  (cons (inv (mkEdge v0 v1))
  (nil v0))))

rot : dart -> dart
rot d = sigma graphRot (alpha d)
-- Both fail the section check (they are valid paths but not sections).
p01210NotSection : sectionParse rot p0120 ≡ nothing
p01210NotSection = refl

psection : sectionParse rot p0210 ≡ just _
psection = refl


