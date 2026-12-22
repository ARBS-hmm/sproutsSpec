module paths where

open import core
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

data path : (head curr : Vertex) -> (len : ℕ) -> Vec dart len -> Set where
  nil  : (x : Vertex) -> path x x 0 []
  cons : ∀ {x y z n} {es : Vec dart n} -> 
    (e : Edge x y) -> path y z n es -> 
    path x z (suc n) (mkDart e ∷ es)

alpha : (d : dart) -> dart
alpha (mkDart (inv e)) = mkDart e
alpha (mkDart e)  = mkDart (inv e)

_≢_ : ∀ {a} {A : Set a} → A → A → Set a
x ≢ y = ¬ (x ≡ y)

data arc : ∀ {n k ds} -> (x y : Vertex) -> 
  (r : rotMap n) -> path x y k ds -> (head root : dart) ->
    Set where
  root : ∀ {x y n} {r : rotMap n} -> (e : Edge x y) ->
    arc x y r (cons e (nil y)) (mkDart e) (mkDart e)
  step : ∀ {x y n z head root} {r : rotMap n} -> {k : ℕ} {ds : Vec dart k}
    -> (new : Edge z x)
    -> (rho : path x y k ds)
    -> {{((mkDart new) ≢ root)}}
    -> (sigma r (alpha (mkDart new)) ≡ head)
    -> arc x y r rho head root 
    -> arc z y r (cons new rho) (mkDart new) root

pathAppend : ∀ {x y z m n xs ys}
           → path x y m xs
           → path y z n ys
           → path x z (m + n) (xs Data.Vec.++ ys)

pathAppend (nil x) p2 = p2
pathAppend (cons e p1) p2 = cons e (pathAppend p1 p2)

snocV : ∀ {a n} {A : Set a} → Vec A n → A → Vec A (suc n)
snocV []       a = a ∷ []
snocV (x ∷ xs) a = x ∷ snocV xs a

pathSnoc : ∀ {x y z k es}
         → path x y k es → (e : Edge y z)
         → path x z (suc k) (snocV es (mkDart e))
pathSnoc (nil x)       e = cons e (nil _)
pathSnoc (cons e' p)   e = cons e' (pathSnoc p e)

data rotate {k m : ℕ} {r : rotMap m} :
  ∀ {u v len head1 head2 root1 root2}
    {ds1 ds2 : Vec dart len}
    {p1 : path u u len ds1} {p2 : path v v len ds2}
  → Fin (suc k)
  → arc u u r p1 head1 root1
  → arc v v r p2 head2 root2
  → Set where

  self : ∀ {u len head root} {ds : Vec dart (suc len)}
           {p : path u u (suc len) ds}
           {a : arc u u r p head root}
       → rotate zero a a

  rebase : ∀ {u x y len head1 head3 root1 root2} {t : Fin k}
             {ds : Vec dart (suc len)} {es : Vec dart len}
             {p : path u u (suc len) ds}
             {e : Edge x y} {p' : path y x len es}
             {a1 : arc u u r p head1 root1}
             {a2 : arc x x r (cons e p') (mkDart e) root2}
             {a3 : arc y y r (pathSnoc p' e) head3 (mkDart e)}
         → rotate (inject₁ t) a1 a2
         → rotate (suc t) a1 a3

data linkOrientation : Set where
  external : linkOrientation
  internal : linkOrientation

insertRot : ∀ {v} → (eta : Vertex) -> linkOrientation → Rot v → Rot v
insertRot eta m r = ?

rotMap-extension : ∀ {n} -> (eta target : Vertex) -> linkOrientation -> rotMap n -> rotMap n
rotMap-extension eta target m nil = nil
rotMap-extension eta target m (cons center rot r) with (center vertexEq target)
... | no _  = cons center rot (rotMap-extension eta target m r)
... | yes p = cons center (insertRot eta m rot) r
