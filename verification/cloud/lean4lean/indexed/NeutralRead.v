(** A selected row is a forwarding definition or a monomorphic
    assumption of the same unary type. Axiom rows have no body.
    The empty forwarding body is a different case. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations.
From Joint Require Import Arrows BottomView PrefixMatchAlias SeedTower ComposeData PickTable.
From Joint Require StreamRead PickRead SpineInfer.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Definition rows := list (option word).
Section Selected.
Variables (ns:list name) (a:Arrows.tree) (env:environment).
Definition ax i := entry assumption (at_name ns i) [] (paint (D a)) (EBVar 0).
Definition known i (o:option word) :=
  match o with
  | None=>find_decl (at_name ns i) env=Some (ax i)
  | Some w=>below i w /\ find_decl (at_name ns i) env=Some (node ns a i w)
  end.

Definition terminal i :=
  match find_decl (at_name ns i) env with
  | Some (Build_declaration n [] ty None DAssumption HintOpaque)=>
    name_eqb n (at_name ns i) && StreamRead.same (D a) ty
  | _=>false
  end.
Lemma terminal_iff i : terminal i=true <-> find_decl (at_name ns i) env=Some (ax i).
Proof.
  unfold terminal. split.
  - destruct (find_decl _ _) as [[n ps ty v k h]|];[|discriminate].
    destruct ps,v,k,h;try discriminate.
    rewrite andb_true_iff,StreamRead.exact. intros [eq ->].
    apply name_eqb_eq in eq. now subst n.
  - intro hit. rewrite hit. unfold ax,entry.
    now rewrite name_eqb_refl,(proj2 (StreamRead.exact (D a) _) eq_refl).
Qed.
Definition slot i :=
  if terminal i then Some None else option_map (@Some word) (PickRead.slot ns a env i).

Lemma slot_iff i o : separate ns -> i<=length ns ->
  (slot i=Some o <-> known i o).
Proof.
  intros sep len. unfold slot. destruct (terminal i) eqn:yes.
  - apply terminal_iff in yes. destruct o;cbn [known];rewrite yes.
    + split;[discriminate|intros [_ eq];discriminate].
    + split;reflexivity.
  - destruct o as [w|];cbn [known].
    + rewrite <- (@PickRead.slot_iff ns a env i w sep len).
      destruct (PickRead.slot ns a env i);cbn;split;congruence.
    + rewrite <-terminal_iff,yes. destruct (PickRead.slot ns a env i);split;discriminate.
Qed.

Fixpoint visible (xs:rows) :=
  match xs with []=>True | o::ys=>visible ys /\ known (length ys) o end.
Fixpoint prefix n : option rows :=
  match n with
  | 0=>Some []
  | S i=>match prefix i,slot i with
         | Some xs,Some o=>Some (o::xs)
         | _,_=>None
         end
  end.
Lemma recover n xs : separate ns -> n<=length ns ->
  (prefix n=Some xs <-> length xs=n /\ visible xs).
Proof.
  intro sep. induction n as [|i ih] in xs|-*;intro len.
  - destruct xs;[split;[intro;split;constructor|reflexivity]|split;[discriminate|intros [bad _];discriminate]].
  - cbn [prefix]. split.
    + destruct (prefix i) as [ys|];[|discriminate].
      destruct (slot i) as [o|] eqn:read;[|discriminate].
      intro yes. injection yes as <-.
      destruct (proj1 (ih ys ltac:(lia)) eq_refl) as [eq vis].
      apply slot_iff in read;try assumption;try lia.
      cbn [length visible]. rewrite eq. auto.
    + destruct xs as [|o ys];[intros [bad _];discriminate|].
      cbn [length visible]. intros [eq [vis known']]. injection eq as <-.
      rewrite (proj2 (ih ys ltac:(lia)) (conj eq_refl vis)),
        (proj2 (@slot_iff (length ys) o sep ltac:(lia)) known'). reflexivity.
Qed.

Definition accept := if PickRead.unique ns then prefix (length ns) else None.
Theorem slice xs : accept=Some xs <-> separate ns /\ length xs=length ns /\ visible xs.
Proof.
  unfold accept. rewrite <-PickRead.dictionary. destruct (PickRead.unique ns) eqn:h.
  - rewrite recover by (try lia;now apply PickRead.dictionary). tauto.
  - split;[discriminate|intros [bad _];discriminate].
Qed.

Lemma lookup xs i : visible xs -> i<length xs -> exists o,known i o.
Proof.
  induction xs as [|o ys ih];cbn [visible length];[lia|].
  intros [vis ok] lt. destruct (Nat.eq_dec i (length ys)) as [->|ne].
  - now exists o.
  - apply ih;[assumption|lia].
Qed.
Lemma found xs w : visible xs -> below (length xs) w ->
  Forall (SpineInfer.found env) (edges ns a w).
Proof.
  intro see. induction 1 as [|i w lt _ ih];constructor;[|exact ih].
  destruct (@lookup xs i see lt) as [[u|] hit].
  - exists exposed,(value ns a u). exact (proj2 hit).
  - exists assumption,(EBVar 0). exact hit.
Qed.
End Selected.

Print Assumptions terminal_iff.
Print Assumptions slot_iff.
Print Assumptions recover.
Print Assumptions slice.
Print Assumptions lookup.
Print Assumptions found.
