module cycle where

open import core using (
    free;
    Vertex;mkVertex;
    Edge;mkEdge;
    path;nil;cons
  )
open import Data.Nat using (ℕ; zero; suc)
open import Data.Bool using (Bool;true;false)
open import Data.List using (List; []; _∷_)
open import Data.Product using (Σ; _,_)
open import Data.Fin using (Fin; zero; suc)
open import Data.Vec using (Vec; []; _∷_; lookup; map; tabulate)
open import Function using (id)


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

c : path v1 v4 3 ((core.mkDart e34) ∷ (core.mkDart e23) ∷ (core.mkDart e12) ∷ [])
c = cons e34 (cons e23 (cons e12 (nil v1)))

