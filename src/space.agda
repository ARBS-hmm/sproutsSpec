module space where

open import core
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
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst; cong)
open import Relation.Nullary.Decidable using (⌊_⌋)
open import Relation.Nullary.Negation using (¬_)
open import Data.Vec.Relation.Unary.Unique.Propositional using (Unique)
open import Data.Vec.Relation.Unary.Unique.Propositional using (Unique)
open import Data.Vec.Relation.Unary.AllPairs using ([]; _∷_)
open import Data.Vec.Membership.DecPropositional using (_∈?_)
open import Data.Vec.Relation.Unary.AllPairs using ([]; _∷_; allPairs?)
open import Relation.Nullary.Decidable using (¬?)

data path : (head curr : Vertex) -> (len : ℕ) -> Set where
  nil  : (x : Vertex) -> path x x 0
  cons : forall {x y z n} ->
    (e : Edge x y) -> path y z n ->
    path x z (suc n)

data section (r : dart -> dart) :
  (head tail : Vertex) ->
  (len : ℕ) -> path head tail len -> Set where
  point : forall x -> section r x x 0 (nil x)
  step : forall {x y} -> (e : Edge x y) -> section r x y 1 (cons e (nil y))
  cons : forall {x y z w n}
         {e1 : Edge x y} {e0 : Edge y z} {rest : path z w n} ->
    r (mkDart e1) ≡ mkDart e0 ->
    section r y w (suc n) (cons e0 rest) ->
    section r x w (suc (suc n)) (cons e1 (cons e0 rest))


pathAppend : forall {x y z m n} -> path x y m -> path y z n -> 
  path x z (m + n)
pathAppend (nil x)     p2 = p2
pathAppend (cons e p1) p2 = cons e (pathAppend p1 p2)

pathSnoc : forall {x y z k} -> path x y k -> (e : Edge y z)
         -> path x z (suc k)
pathSnoc (nil x)     e = cons e (nil _)
pathSnoc (cons e' p) e = cons e' (pathSnoc p e)

pathRev : forall {x y n} -> path x y n -> path y x n
pathRev (nil x) = nil x
pathRev (cons (fwd e u v) p) = pathSnoc (pathRev p) (bwd e u v)
pathRev (cons (bwd e u v) p) = pathSnoc (pathRev p) (fwd e u v)

data pathCycle {x n} (p : path x x (suc n)) :
  forall {y} -> path y y (suc n) -> ℕ -> Set where
  rzero : pathCycle p p 0
  rsuc  : forall {y z k} {e : Edge y z} {q : path z y n} ->
    pathCycle p (cons e q) k ->
    pathCycle p (pathSnoc q e) (suc k)

lastDart : forall {x y n} -> path x y (suc n) -> dart
lastDart (cons e (nil _))         = mkDart e
lastDart (cons _ (cons e' p'))    = lastDart (cons e' p')

firstDart : forall {x y n} -> path x y (suc n) -> dart
firstDart (cons e _) = mkDart e

darts : forall {x y n} -> path x y n -> Vec dart n
darts (nil _)    = []
darts (cons e p) = mkDart e ∷ darts p

decideSection : ∀ {x y n} (r : dart → dart) (p : path x y n) →
  Dec (section r x y n p)
decideSection r (nil x)          = yes (point x)
decideSection r (cons e (nil y)) = yes (step e)
decideSection r (cons e1 (cons e0 rest))
  with r (mkDart e1) dartEq mkDart e0 | decideSection r (cons e0 rest)
... | yes q | yes s = yes (cons q s)
... | no ¬q | _     = no (λ { (cons q _) → ¬q q })
... | _     | no ¬s = no (λ { (cons _ s) → ¬s s })

decideCycle : ∀ {x n} (r : dart → dart) (p : path x x (suc n)) →
  Dec (r (lastDart p) ≡ firstDart p)
decideCycle r p = r (lastDart p) dartEq firstDart p

decideUnique : ∀ {n} (xs : Vec dart n) → Dec (Unique xs)
decideUnique = allPairs? (λ a b → ¬? (a dartEq b))

decideOneLoop : ∀ {x n} (p : path x x (suc n)) →
  Dec (Unique (darts p))
decideOneLoop p = decideUnique (darts p)

sectionAppend : ∀ {r x y z m n}
  {p : path x y (suc m)} {q : path y z (suc n)} →
  section r x y (suc m) p →
  r (lastDart p) ≡ firstDart q →
  section r y z (suc n) q →
  section r x z (suc m + suc n) (pathAppend p q)
sectionAppend {q = cons _ _} (step e) j t = cons j t
sectionAppend (cons c s)              j t = cons c (sectionAppend s j t)

data orientation : Set where
  root  : orientation
  inner : orientation

record space {n : ℕ} (r : rotMap n) (m : orientation) {bp : Vertex} {len : ℕ}
  (del : path bp bp (suc len)) : Set where
  constructor mkSpace
  field
    adj   : section (phi r) bp bp (suc len) del
    cycle : (phi r) (lastDart del) ≡ firstDart del
    once : Unique (darts del)

data spaceTy {n}(r : rotMap n) : orientation -> Set where
  s0 : spaceTy r inner
  pt : Vertex -> spaceTy r root
  sp : forall {m bp len} {del : path bp bp (suc len)}
     -> space r m del
     -> spaceTy r m

parseSpace : forall {n} -> (r : rotMap n) (m : orientation) {bp : Vertex} {len : ℕ}
  (del : path bp bp (suc len)) → Maybe (space r m del)
parseSpace r m del
  with decideSection (phi r) del
... | no nadj = nothing
... | yes adj
  with decideCycle (phi r) del
... | no ncycle = nothing
... | yes cycle
  with decideOneLoop del
... | no nonce = nothing
... | yes once = just (mkSpace adj cycle once)

{--
data rotate (idx : ℕ) : forall {r m bp1 bp2 del1 del2} ->
  Fin (suc idx) ->
  space r m {bp1} {idx} del1 ->
  space r m {bp2} {idx} del2 ->
  Set where

  self : forall {r m bp del} {s : space r m {bp} {idx} del} ->
    rotate idx zero s s
  rebase : forall {r m bp1 bp2 bp3 del1 p2 e} {k : Fin idx}
           {s1 : space r m {bp1} {idx} del1}
           {s2 : space r m {bp2} {idx} (cons e p2)}
           {s3 : space r m {bp3} {idx} (pathSnoc p2 e)} ->
           (e  : Edge bp2 bp3) ->
           (p2 : path bp3 bp2 idx) ->
    rotate idx (inject₁ k) s1 s2 ->
    rotate idx (suc k)     s1 s3
--}

data rotate {n : ℕ} (r : rotMap n) (idx : ℕ) : forall {m : orientation} ->
  Fin (suc idx) ->
  (u v : spaceTy r m) -> Set where
  self : forall {m} {s : spaceTy r m} ->
    rotate r idx zero s s
  rebase : forall {m bp1 bp2 bp3 del1 p2 e}
           {k : Fin idx}
           {s1 : space r m {bp1} {idx} del1}
           {s2 : space r m {bp2} {idx} (cons e p2)}
           {s3 : space r m {bp3} {idx} (pathSnoc p2 e)} ->
           (e  : Edge bp2 bp3) ->
           (p2 : path bp3 bp2 idx) ->
    rotate r idx (inject₁ k) (sp s1) (sp s2) ->
    rotate r idx (suc k)     (sp s1) (sp s3)

data Prefix : forall {x y z k n} -> path x y k -> path x z n -> Set where
  pnil  : forall {x z n} {q : path x z n} -> Prefix (nil x) q
  pcons : forall {x w y z k n} {e : Edge x w}
            {p : path w y k} {q : path w z n} ->
    Prefix p q -> Prefix (cons e p) (cons e q)

data Infix : forall {x y u v k n} -> path x y k -> path u v n -> Set where
  here  : forall {x y z k n} {p : path x y k} {q : path x z n} ->
    Prefix p q -> Infix p q
  there : forall {x y u w v k n} {p : path x y k}
            {e : Edge u w} {q : path w v n} ->
    Infix p q -> Infix p (cons e q)

data SubSection {k r m bp n del} (s : space {k} r m {bp} {n} del)
  {x y k} (rho : path x y k) : Set where
  sub : forall {j} {del' : path x x (suc n)} ->
    pathCycle del del' j ->
    Prefix rho del' ->
    SubSection s rho

data Concat : forall {x y z a b c} ->
  path x y a -> path y z b -> path x z c -> Set where
  cnil  : forall {y z b} {q : path y z b} ->
    Concat (nil y) q q
  ccons : forall {x v y z a b c} {e : Edge x v}
            {p : path v y a} {q : path y z b} {w : path v z c} ->
    Concat p q w ->
    Concat (cons e p) q (cons e w)

data Split {k r m bp n del} (s : space {k} r m {bp} {n} del)
  {x y a b} (p : path x y a) (q : path y x b) : Set where
  split : forall {j} {del' : path x x (suc n)} ->
    pathCycle del del' j ->
    Concat p q del' ->
    Split s p q

