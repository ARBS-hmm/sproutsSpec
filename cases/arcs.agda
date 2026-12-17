module arcs where

open import core
open import paths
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

v0 v1 v2 v3 v4 v5 v6 v7 : Vertex
v0 = mkVertex (free 0)
v1 = mkVertex (free 1)
v2 = mkVertex (free 2)
v3 = mkVertex (free 3)
v4 = mkVertex (free 4)
v5 = mkVertex (free 5)
v6 = mkVertex (free 6)
v7 = mkVertex (free 7)

graphRot : rotMap 8
graphRot =
  cons v0 (r1 (mkEdge v0 v1) {atomD})
  (cons v1 (r3 (inv (mkEdge v0 v1)) (mkEdge v1 v2) (mkEdge v1 v7) {dualD} {atomD} {atomD})
  (cons v2 (r3 (inv (mkEdge v1 v2)) (mkEdge v2 v3) (mkEdge v2 v4) {dualD} {atomD} {atomD})
  (cons v3 (r2 (inv (mkEdge v2 v3)) (mkEdge v3 v4) {dualD} {atomD})
  (cons v4 (r3 (inv (mkEdge v2 v4)) (inv (mkEdge v3 v4)) (mkEdge v4 v5) {dualD} {dualD} {atomD})
  (cons v5 (r3 (mkEdge v5 v7) (inv (mkEdge v4 v5)) (mkEdge v5 v6) {atomD} {dualD} {atomD})
  (cons v6 (r1 (inv (mkEdge v5 v6)) {dualD})
  (cons v7 (r2 (inv (mkEdge v1 v7)) (inv (mkEdge v5 v7)) {dualD} {dualD})
  nil)))))))

e32 : Edge v3 v2
e32 = inv (mkEdge v2 v3)

e43 : Edge v4 v3
e43 = inv (mkEdge v3 v4)

e24 : Edge v2 v4
e24 = mkEdge v2 v4

a1 : arc v3 v2 graphRot (cons e32 (nil v2)) (mkDart e32) (mkDart e32)
a1 = root e32

a2 : arc v4 v2 graphRot (cons e43 (cons e32 (nil v2))) (mkDart e43) (mkDart e32)
a2 = step e43 (cons e32 (nil v2)) {(λ ())} refl a1

a3 : arc v2 v2 graphRot (cons e24 (cons e43 (cons e32 (nil v2)))) (mkDart e24) (mkDart e32)
a3 = step e24 (cons e43 (cons e32 (nil v2))) {(λ ())} refl a2
