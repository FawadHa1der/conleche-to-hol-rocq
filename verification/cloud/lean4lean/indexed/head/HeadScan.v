(** Demand-driven expansion. Only the head is inspected. A word can
    be ill-typed, cyclic, open or followed by an unknown constant. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Fixpoint wrap (w:list name) (x:expr) :=
  match w with []=>x | i::u=>EApp (EConst i []) (wrap u x) end.
Fixpoint parse (x:expr) : option (list name) :=
  match x with
  | EBVar 0=>Some []
  | EApp (EConst i []) t=>option_map (cons i) (parse t)
  | _=>None
  end.
Lemma encode w : parse (wrap w (EBVar 0))=Some w.
Proof. induction w;[reflexivity|]. cbn [wrap parse]. now rewrite IHw. Qed.
Lemma decode x w : parse x=Some w -> x=wrap w (EBVar 0).
Proof.
  induction x in w|-*;try discriminate.
  - destruct n;[|discriminate]. intro h. injection h as <-. reflexivity.
  - destruct x1;try discriminate. destruct l;try discriminate.
    cbn [parse]. destruct (parse x2);[|discriminate].
    intro h. injection h as <-. cbn [wrap]. now rewrite (IHx2 _ eq_refl).
Qed.

Inductive instruction := Absent | Terminal | Forward (body:list name).
Definition read env n :=
  match find_decl n env with
  | None=>Some Absent
  | Some (Build_declaration _ [] _ None DAssumption _)=>Some Terminal
  | Some (Build_declaration _ [] _ (Some (ELam _ _ _ t)) DDefinition _)=>
    option_map Forward (parse t)
  | _=>None
  end.

Inductive finish := Spent | Missing (n:name) | Held (n:name) (tail:list name).
Definition report := (list name * finish)%type.
Definition prefix (n:name) (r:report) := (n::fst r,snd r).
Definition observed ds stop :=
  ds++match stop with Spent=>[] | Missing n | Held n _=>[n] end.

(** None is deliberately inconclusive. Either the argument was
    exposed or the current declaration is outside the instruction set. *)
Fixpoint scan (env:environment) rounds (word:list name) : option report :=
  match rounds with
  | 0=>Some ([],Spent)
  | S m=>match word with
    | []=>None
    | n::tail=>match read env n with
      | Some Absent=>Some ([],Missing n)
      | Some Terminal=>Some ([],Held n tail)
      | Some (Forward u)=>option_map (prefix n) (scan env m (u++tail))
      | None=>None
      end
    end
  end.

Theorem replay env m w ds z : scan env m w=Some (ds,z) ->
  forall other,(forall n,In n (observed ds z) -> read other n=read env n) ->
    scan other m w=Some (ds,z).
Proof.
  induction m as [|m ih] in w,ds,z|-*;[intros hit other _;exact hit|].
  destruct w as [|n t];[discriminate|]. cbn [scan].
  destruct (read env n) as [[| |u]|] eqn:get;[| | |discriminate].
  - intro h. injection h as <- <-. intros e agree. now rewrite (agree n (or_introl eq_refl)),get.
  - intro h. injection h as <- <-. intros e agree. now rewrite (agree n (or_introl eq_refl)),get.
  - destruct (scan env m (u++t)) as [[xs last]|] eqn:sub;[|discriminate].
    intro h. injection h as <- <-. intros e agree.
    rewrite (agree n (or_introl eq_refl)),get.
    now rewrite (ih _ _ _ sub e (fun x mem=>agree x (or_intror mem))).
Qed.

Theorem clock env m w ds z : scan env m w=Some (ds,z) ->
  match z with Spent=>length ds=m | _=>length ds<m end.
Proof.
  induction m as [|m ih] in w,ds,z|-*.
  - intro h. injection h as <- <-. reflexivity.
  - destruct w as [|n t];[discriminate|]. cbn [scan].
    destruct (read env n) as [[| |u]|];[| | |discriminate].
    1-2: intro h;injection h as <- <-;cbn;lia.
    destruct (scan env m (u++t)) as [[xs last]|] eqn:sub;[|discriminate].
    intro h. injection h as <- <-. specialize (ih _ _ _ sub).
    destruct last;cbn [length] in *;lia.
Qed.

Theorem stable env m w ds z : scan env m w=Some (ds,z) -> z<>Spent ->
  forall k,scan env k w=Some (if length ds <? k then (ds,z) else (firstn k ds,Spent)).
Proof.
  induction m as [|m ih] in w,ds,z|-*.
  - intro h. injection h as <- <-. contradiction.
  - destruct w as [|n t];[discriminate|]. cbn [scan].
    destruct (read env n) as [[| |u]|] eqn:get;[| | |discriminate].
    1-2: intro h;injection h as <- <-;intros _ [|k];[reflexivity|cbn [scan];now rewrite get].
    destruct (scan env m (u++t)) as [[xs last]|] eqn:sub;[|discriminate].
    intro h. injection h as <- <-. intros ends [|k];[reflexivity|].
    cbn [scan]. rewrite get,(ih _ _ _ sub ends k).
    replace (length (n::xs) <? S k) with (length xs <? k) by reflexivity.
    destruct (length xs <? k);reflexivity.
Qed.

Theorem loop env n u : read env n=Some (Forward (n::u)) ->
  forall m t,scan env m (n::t)=Some (repeat n m,Spent).
Proof.
  intro get. induction m as [|m ih];intro t;[reflexivity|].
  cbn [scan]. rewrite get. cbn [List.app]. now rewrite ih.
Qed.

Print Assumptions encode.
Print Assumptions decode.
Print Assumptions replay.
Print Assumptions clock.
Print Assumptions stable.
Print Assumptions loop.
