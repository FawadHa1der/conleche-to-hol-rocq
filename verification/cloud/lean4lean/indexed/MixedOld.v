(** Project a mixed old dictionary to the input of the existing
    forwarding reader. The projection only witnesses readability.
    Evaluation and admission continue to use the original table.
    In particular no lookup may skip a malformed first hit. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations.
From Joint Require Import Arrows BottomView PrefixMatchAlias SeedTower ComposeData PickTable.
From Joint Require PickRead AppendPickCore SliceNames NeutralRead NeutralRaw.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Definition fill d :=
  match d with
  | Build_declaration n [] ty None DAssumption HintOpaque =>
      match ty with
      | EPi NameAnon BDefault dom _ =>
          entry exposed n [] ty (ELam NameAnon BDefault dom (EBVar 0))
      | _ => d
      end
  | _ => d
  end.
Definition project (env:environment) := map fill env.

Lemma shape d : fill d=d \/ exists n dom cod,
  d=entry assumption n [] (EPi NameAnon BDefault dom cod) (EBVar 0).
Proof.
  destruct d as [n ps ty v k h].
  destruct ps;[|left;reflexivity]. destruct v;[left;reflexivity|].
  destruct k;try solve [left;reflexivity].
  destruct h;try solve [left;reflexivity].
  destruct ty;try solve [left;reflexivity].
  destruct n0,b;try solve [left;reflexivity].
  right. do 3 eexists. reflexivity.
Qed.

Lemma key d : decl_name (fill d)=decl_name d.
Proof. destruct (shape d) as [->|(n & dom & cod & ->)];reflexivity. Qed.

Lemma find n env :
  find_decl n (project env)=option_map fill (find_decl n env).
Proof.
  unfold project. induction env as [|d env ih];[reflexivity|].
  cbn [map find_decl]. rewrite key,ih. destruct (name_eqb _ _);reflexivity.
Qed.

Lemma fresh n env : find_decl n (project env)=None <-> find_decl n env=None.
Proof. rewrite find. destruct (find_decl n env);cbn [option_map];split;congruence. Qed.

Section Reader.
Variables (ns:list name) (a:Arrows.tree) (env:environment).

Lemma preimage d i w :
  fill d=node ns a i w -> d=node ns a i w \/ d=NeutralRead.ax ns a i.
Proof.
  destruct (shape d) as [same|(n & dom & cod & ->)].
  - rewrite same. now left.
  - intro eq. right.
    pose proof (f_equal decl_name eq) as name_eq.
    pose proof (f_equal decl_type eq) as type_eq.
    change (n=at_name ns i) in name_eq.
    change (EPi NameAnon BDefault dom cod=paint (D a)) in type_eq.
    now rewrite name_eq,type_eq.
Qed.

Lemma forward xs : NeutralRead.visible ns a env xs ->
  exists gs,length gs=length xs /\ valid gs /\ PickRead.visible ns a (project env) gs.
Proof.
  induction xs as [|o xs ih].
  - intro. exists []. repeat split.
  - intros [seen hit]. destruct (ih seen) as (gs & len & good & prior).
    destruct o as [w|].
    + destruct hit as [small get]. exists (w::gs).
      cbn [length valid PickRead.visible]. rewrite len,find,get.
      split;[reflexivity|]. split;[auto|]. split;[assumption|reflexivity].
    + exists ([]::gs). cbn [length valid PickRead.visible].
      cbn [NeutralRead.known] in hit. rewrite len,find,hit.
      split;[reflexivity|]. split;[split;[constructor|assumption]|].
      split;[assumption|reflexivity].
Qed.

Lemma backward gs : valid gs -> PickRead.visible ns a (project env) gs ->
  exists xs,length xs=length gs /\ NeutralRead.visible ns a env xs.
Proof.
  induction gs as [|w gs ih].
  - intros. exists []. repeat split.
  - intros [small good] [prior hit].
    destruct (ih good prior) as (xs & len & seen).
    rewrite find in hit.
    destruct (find_decl (at_name ns (length gs)) env) as [d|] eqn:get;[|discriminate].
    injection hit as same. destruct (preimage same) as [-> | ->].
    + exists (Some w::xs). cbn [length NeutralRead.visible NeutralRead.known]. rewrite len. auto.
    + exists (None::xs). cbn [length NeutralRead.visible NeutralRead.known]. rewrite len. auto.
Qed.
End Reader.

Theorem old p a env rs : separate (NeutralRaw.names p rs) ->
  ((exists xs,length xs=length p /\ NeutralRead.visible (NeutralRaw.names p rs) a env xs) <->
    SliceNames.readable p a (project env)).
Proof.
  set (ns:=NeutralRaw.names p rs). intro sep.
  assert (front:firstn (length p) ns=p).
  { unfold ns,NeutralRaw.names. rewrite firstn_app,firstn_all,Nat.sub_diag. now rewrite app_nil_r. }
  assert (room:length p<=length ns) by (unfold ns,NeutralRaw.names;rewrite length_app;lia).
  split.
  - intros (xs & len & vis).
    destruct (forward vis) as (gs & size & good & seen).
    rewrite len in size. exists gs. rewrite <-front at 1.
    rewrite <-size at 1.
    apply AppendPickCore.initial;[lia|]. split;[|auto].
    apply AppendPickCore.unique in sep. intros i j lt bound. apply sep;lia.
  - intros [gs ok]. apply PickRead.slice in ok as (_ & len & good & seen).
    rewrite <-front in seen.
    apply (@AppendPickCore.lift_visible ns (length p) a (project env) gs good
      ltac:(lia) room) in seen.
    destruct (@backward ns a env gs good seen) as (xs & size & vis).
    exists xs. rewrite size. auto.
Qed.

Print Assumptions shape.
Print Assumptions key.
Print Assumptions find.
Print Assumptions fresh.
Print Assumptions preimage.
Print Assumptions forward.
Print Assumptions backward.
Print Assumptions old.
