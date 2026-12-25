(** Decide all unbounded head expansions of a named query. Re-entering
    an active call is fatal. Repeating a call after it returns is fine.
    The bound limits nested calls, independently of the output length. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax.
From Front Require Import HeadScan HeadPath HeadPump.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition equal (x y:name) : {x=y}+{x<>y}.
Proof.
  destruct (name_eqb x y) eqn:e;[left;now apply name_eqb_eq|].
  right. intros ->. now rewrite name_eqb_refl in e.
Defined.

Section Analyze.
Variable env:environment.
Definition keys := map decl_name env.
Definition room (k:nat) stack :=
  NoDup stack /\ incl stack keys /\ length keys<=k+length stack.
Definition active stack w := forall n,In n stack ->
  exists ds t,ds<>[] /\ path env [n] ds (w++t).

Fixpoint walk (recurse:list name -> list name -> option summary)
    (stack w:list name) : option summary :=
  match w with
  | []=>Some ([],[])
  | n::tail=>
    match read env n with
    | Some (Forward u)=>
      if in_dec equal n stack then None else
      match recurse (n::stack) u with
      | None=>None
      | Some (ds,[])=>match walk recurse stack tail with
        | None=>None
        | Some (es,r)=>Some (n::ds++es,r)
        end
      | Some (ds,r)=>Some (n::ds,r++tail)
      end
    | _=>Some ([],w)
    end
  end.
Fixpoint nest k :=
  match k with
  | 0=>walk (fun _ _=>None)
  | S h=>walk (nest h)
  end.
Definition decide := nest (length keys) [].

Lemma present n u : read env n=Some (Forward u) -> In n keys.
Proof.
  unfold read,keys.
  destruct (find_decl n env) as [d|] eqn:hit;[|discriminate].
  intros _. clear -hit. revert hit. generalize env. intros table hit. induction table as [|x table ih];[discriminate|].
  cbn [find_decl] in hit. destruct (name_eqb _ _) eqn:eq.
  - apply name_eqb_eq in eq. now left.
  - right. now apply ih.
Qed.

Lemma more k stack n u :
  room k stack -> read env n=Some (Forward u) -> ~In n stack ->
  k<>0 /\ room (k-1) (n::stack).
Proof.
  intros (nd & sub & bound) get fresh.
  assert (ok:NoDup (n::stack)) by now constructor.
  assert (inc:incl (n::stack) keys).
  { intros x [<-|hit];[now apply present with u|now apply sub]. }
  pose proof (NoDup_incl_length ok inc) as small. cbn [length] in small.
  split;[lia|]. split;[exact ok|]. split;[exact inc|]. cbn [length]. lia.
Qed.

Lemma descend stack n t u : active stack (n::t) ->
  read env n=Some (Forward u) -> active (n::stack) u.
Proof.
  intros act get x [<-|hit].
  - exists [n],[]. split;[discriminate|]. eapply move;[exact get|constructor].
  - destruct (act _ hit) as (ds & rest & non & steps).
    exists (ds++[n]),(t++rest). split;[destruct ds;discriminate|].
    eapply chain;[exact steps|]. eapply move;[exact get|constructor].
Qed.

Lemma resume stack n t ds : active stack (n::t) ->
  path env (n::t) ds t -> active stack t.
Proof.
  intros act run x hit. destruct (act _ hit) as (es & rest & non & steps).
  exists (es++ds),rest. split;[destruct es;[contradiction|discriminate]|].
  eapply chain;[exact steps|now apply suffix].
Qed.

Lemma forever u t m xs : scan env m u=Some (xs,Spent) ->
  scan env m (u++t)=Some (xs,Spent).
Proof.
  induction m as [|m ih] in u,xs|-*;[trivial|].
  destruct u as [|n v];[discriminate|]. cbn [List.app scan].
  destruct (read env n) as [[| |w]|];try discriminate.
  destruct (scan env m (w++v)) as [[es z]|] eqn:sub;[|discriminate].
  intro yes. injection yes as <- ->. now rewrite app_assoc,(ih _ _ sub).
Qed.

Lemma walk_ok k recurse :
  (forall stack u,room (k-1) stack -> k<>0 -> active stack u ->
     correct env u (recurse stack u)) ->
  forall stack w,room k stack -> active stack w -> correct env w (walk recurse stack w).
Proof.
  intros rec stack w bound. induction w as [|n t ih];intro act.
  - split;[constructor|exact I].
  - cbn [walk]. destruct (read env n) as [[| |u]|] eqn:get.
    1,2,4: split;[constructor|cbn [final];now rewrite get].
    destruct (in_dec equal n stack) as [seen|fresh].
    + destruct (act _ seen) as (ds & rest & non & steps).
      exact (@pump env n ds (t++rest) steps non t).
    + destruct (@more k stack n u bound get fresh) as [pos room'].
      specialize (rec (n::stack) u room' pos (@descend stack n t u act get)).
      destruct (recurse _ _) as [[ds [|j tail]]|].
      * destruct rec as [sub _].
        assert (front:path env (n::t) (n::ds) t).
        { eapply move;[exact get|]. exact (@suffix env u ds [] t sub). }
        specialize (ih (@resume stack n t _ act front)).
        destruct (walk _ _ _) as [[es r]|].
        -- split;[exact (@chain env _ _ _ _ _ front (proj1 ih))|exact (proj2 ih)].
        -- exact (@before env _ _ _ front ih).
      * destruct rec as [sub endp]. split.
        -- eapply move;[exact get|now apply suffix].
        -- exact endp.
      * unfold correct in rec |- *. intros [|m].
        -- exists [];reflexivity.
        -- cbn [scan]. rewrite get. destruct (rec m) as [xs spent].
           exists (n::xs). rewrite (@forever u t m xs spent). reflexivity.
Qed.

Lemma nest_ok k stack w : room k stack -> active stack w ->
  correct env w (nest k stack w).
Proof.
  induction k as [|h ih] in stack,w|-*.
  - apply (@walk_ok 0). congruence.
  - apply (@walk_ok (S h)). intros q v bound _ on.
    replace (S h-1) with h in bound by lia. now apply ih.
Qed.

Theorem sound w : correct env w (decide w).
Proof.
  apply nest_ok.
  - split;[constructor|]. split;[intros n []|lia].
  - intros n [].
Qed.
End Analyze.

Print Assumptions present.
Print Assumptions more.
Print Assumptions descend.
Print Assumptions resume.
Print Assumptions forever.
Print Assumptions walk_ok.
Print Assumptions nest_ok.
Print Assumptions sound.
