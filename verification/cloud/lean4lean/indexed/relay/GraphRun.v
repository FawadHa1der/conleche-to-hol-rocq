(** The public checking price is independent of stack height. The
    analysis needs precisely the height to see a row and local WHNF
    fuel must pay the height in the last round as well. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations EagerPolicy WhnfPolicy SemanticModel.
From Joint Require Import Arrows WeakHead LabelledProgram BottomView BottomSelf SeedTower
  ComposeData ComposeTable ArrowMachine.
From Joint Require ComposeSwitch BottomRawInfer.
From Front Require Import HeadScan HeadPath HeadDecide.
From Front Require HeadDecision HeadExact.
From Bridge Require Double.
From Live Require Metadata.
From Peel Require Strip Lookup Charge Expose Mask Hidden.
From Slots Require Policy.
From Beta Require Batch.
From Relay Require Graph Rewrite Plan Segment.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Lemma depth n h a w :
  Segment.limit n (Graph.stack h a (calls w (EBVar 0)))=Nat.min n h.
Proof.
  induction h as [|h ih] in n|-*.
  - destruct n,w;reflexivity.
  - destruct n as [|n];[reflexivity|].
    change (S (Segment.limit n (Graph.stack h a (calls w (EBVar 0))))=S (Nat.min n h)).
    now rewrite ih.
Qed.

Lemma steps n h a x : n<=h ->
  Batch.reduce n (Graph.stack h a x)=Metadata.layers n (Graph.stack (h-n) a x).
Proof.
  induction n as [|n ih] in h|-*;[now rewrite Nat.sub_0_r|].
  destruct h as [|h];[lia|]. intro le. exact (f_equal EMData (ih h ltac:(lia))).
Qed.

Lemma erase h x : Strip.bare (Metadata.layers h x)=Strip.bare x.
Proof. induction h;[reflexivity|exact IHh]. Qed.
Lemma lengthen h x : Strip.count (Metadata.layers h x)=h+Strip.count x.
Proof. induction h;[reflexivity|exact (f_equal S IHh)]. Qed.

Section Depth.
Variable k:nat.
Definition plan a gs:=Rewrite.table (Segment.limit (S k)) (Graph.rows k a gs).
Definition guide a gs:=Strip.erase (plan a gs).

Lemma translated a w :
  Rewrite.reduce (Segment.limit (S k)) (Graph.stack (S k) a (calls w (EBVar 0)))=
    Metadata.layers (S k) (calls w (EBVar 0)).
Proof. unfold Rewrite.reduce. rewrite depth,Nat.min_id,steps,Nat.sub_diag by lia. reflexivity. Qed.

Lemma recover a gs : guide a gs=table a gs.
Proof.
  unfold guide,plan,Strip.erase,Rewrite.table. induction gs as [|w gs ih];[reflexivity|].
  cbn [Graph.rows map table]. rewrite ih.
  cbn [Graph.item Graph.tagged Rewrite.convert PrefixMatchAlias.entry exposed].
  rewrite translated. cbn [Strip.strip HeadStep.row]. rewrite erase. now destruct w.
Qed.

Lemma hidden a gs : Double.arity (Graph.rows k a gs) 0.
Proof.
  induction gs as [|w gs ih];intros n u hit;[discriminate|].
  unfold read in hit. cbn [Graph.rows find_decl] in hit.
  destruct (name_eqb _ _);[discriminate|]. exact (ih n u hit).
Qed.

Theorem blind n a gs i : n<=k -> i<length gs ->
  read (Rewrite.guide (Segment.limit n) (Graph.rows k a gs)) (index i)=None.
Proof.
  intros small lt. destruct (@Graph.lookup k a gs i lt) as [w get].
  unfold read,Rewrite.guide. rewrite Lookup.lookup,Rewrite.lookup,get.
  cbn [option_map Graph.item Graph.tagged Rewrite.convert PrefixMatchAlias.entry exposed].
  unfold Rewrite.reduce. rewrite depth,Nat.min_l,steps by lia.
  cbn [Strip.strip HeadStep.row]. rewrite erase. destruct (S k-n) eqn:left;[lia|reflexivity].
Qed.

Lemma price a gs n u : read (guide a gs) n=Some (Forward u) ->
  Strip.depth (plan a gs) n=S k.
Proof.
  rewrite recover. unfold read,Strip.depth,plan. rewrite Rewrite.lookup.
  induction gs as [|w gs ih];[discriminate|].
  cbn [Graph.rows table find_decl].
  change (decl_name (Graph.item k a (length gs) w)) with (index (length gs)).
  change (decl_name (node a (length gs) w)) with (index (length gs)).
  destruct (name_eqb _ _);[|exact ih].
  cbn [option_map Graph.item Graph.tagged Rewrite.convert PrefixMatchAlias.entry exposed].
  rewrite translated. cbn [HeadStep.row]. rewrite lengthen. destruct w;intro;cbn [Strip.count calls ComposeTable.call];lia.
Qed.

Lemma charges a gs w ds r : path (guide a gs) w ds r ->
  let e:=plan a gs in
  (Charge.high e ds,Charge.prior e ds,Charge.final_depth e ds)=
  match ds with []=>(0,0,0) | [_]=>(S k+2,0,S k) | _=>(S k+2,S k+2,S k) end.
Proof.
  induction 1 as [|n t u ds r hit sub ih];[reflexivity|].
  pose proof (@price a gs n u hit) as one.
  destruct ds as [|j ds].
  - change ((Charge.high (plan a gs) [n],0,Strip.depth (plan a gs) n)=(S k+2,0,S k)).
    cbn [Charge.high]. rewrite one. now rewrite Nat.max_0_r.
  - cbv zeta in ih |- *. rewrite Charge.shorter,Charge.final_more.
    set (e:=plan a gs) in *.
    change (Charge.high e (n::j::ds)) with (Nat.max (Strip.depth e n+2) (Charge.high e (j::ds))).
    rewrite one.
    generalize dependent (Charge.high e (j::ds)). generalize dependent (Charge.prior e (j::ds)).
    generalize dependent (Charge.final_depth e (j::ds)).
    destruct ds;intros q p l eq;injection eq as -> -> ->;f_equal;[|try reflexivity];f_equal;lia.
Qed.

Definition fee d:= match d with 0=>1 | 1=>k+3 | _=>k+4 end.
Lemma ident_core b f env : core f env [] empty_context (body (ident b))=
  if 1<=?f then Accept (body (ident b)) else Decline OutOfFuel.
Proof. destruct f;reflexivity. Qed.

Theorem evaluate a gs w ds b mode fuel :
  decide (guide a gs) w=Some (ds,[]) ->
  whnf_method (checker_mode mode fuel (Graph.rows k a gs) []) empty_context
    (wrap w (body (ident b)))=
  if (fee (length ds)<=?fuel) && (length ds<?whnf_round_limit mode)
  then Accept (body (ident b)) else Decline OutOfFuel.
Proof.
  intro hit. pose proof (ComposeSwitch.local_identity empty_context b) as pg.
  rewrite (@Plan.exposed _ _ w ds mode [] empty_context _ fuel hit pg).
  apply HeadDecision.finite_iff in hit as [route _].
  pose proof (@charges a gs w ds [] route) as pay.
  destruct fuel as [|f].
  { destruct ds as [|n [|j ds]];[reflexivity| |];
      cbn [length fee];match goal with |- context[?a<=?0]=> destruct (Nat.leb_spec a 0);[lia|reflexivity] end. }
  fold (plan a gs). rewrite (@Expose.method mode _ [] empty_context _ w ds f pg route).
  unfold Expose.answer. destruct ds as [|n [|j ds]].
  - reflexivity.
  - destruct (@Mask.tuple _ _ _ _ _ _ pay) as [p h]. rewrite p,h,ident_core.
    destruct (length [n]<?whnf_round_limit mode) eqn:lt;[|now rewrite andb_false_r].
    cbn [length fee]. destruct (Nat.leb_spec 1 f),(Nat.leb_spec 1 (f-S k)),
      (Nat.leb_spec (k+3) (S f));try lia;reflexivity.
  - destruct (@Mask.tuple _ _ _ _ _ _ pay) as [p h]. rewrite p,h,ident_core.
    destruct (length (n::j::ds)<?whnf_round_limit mode) eqn:lt;[|now rewrite andb_false_r].
    cbn [length fee]. destruct (Nat.leb_spec 1 f),(Nat.leb_spec 1 (f-S k)),
      (Nat.leb_spec (S k+2) f),(Nat.leb_spec (k+4) (S f));try lia;reflexivity.
Qed.

(** This is a raw replacement statement. No inference hypothesis
    is imposed on the replacement. *)
Lemma replace a gs w ds g ps t f :
  decide (guide a gs) w=Some (ds,[]) ->
  program g (body t) ->
  whnf f (Graph.rows k a gs) ps g (wrap w (body t))=
    whnf f (plan a gs) ps g (wrap w (body t)).
Proof.
  intros hit pg. destruct f as [|f];[reflexivity|].
  unfold whnf,checker. rewrite !HeadExact.supported,!BottomRawInfer.support.
  exact (@Plan.exposed _ _ w ds NormalReduction ps g _ (S f) hit pg).
Qed.

Theorem halts a gs w ds g ps t :
  decide (guide a gs) w=Some (ds,[]) ->
  program g (body t) ->
  ((exists fuel y,whnf fuel (Graph.rows k a gs) ps g (wrap w (body t))=Accept y) <->
    length ds<normal_whnf_rounds /\ wh_halts (forget t)).
Proof.
  intros hit pg. pose proof (proj1 (@HeadDecision.finite_iff _ _ _ _) hit) as [route _].
  rewrite <-(@Expose.halts (plan a gs) ps g BottomWorld.bottom t w ds pg route (BottomRawInfer.support _ _)).
  split;intros (f & y & yes);exists f,y.
  - exact (eq_trans (eq_sym (@replace a gs w ds g ps t f hit pg)) yes).
  - now rewrite (@replace a gs w ds g ps t f hit pg).
Qed.

Theorem path gs w : valid gs -> below (length gs) w ->
  exists ds,length ds=pay (scores gs) w /\ forall a,
  decide (guide a gs) (map index w)=Some (ds,[]).
Proof.
  intros good vis. destruct (@Policy.graph_path gs w good vis) as (ds & len & all).
  exists ds. split;[assumption|]. intro a. rewrite recover,<-Hidden.recover. apply all.
Qed.

Theorem closed a gs w t : valid gs -> below (length gs) w -> Arrows.scoped 0 t ->
  ((exists fuel y,whnf fuel (Graph.rows k a gs) [] empty_context (calls w (body t))=Accept y) <->
    pay (scores gs) w<normal_whnf_rounds /\ wh_halts (forget t)).
Proof.
  intros ok vis sc. destruct (@path gs w ok vis) as (ds & len & hit).
  rewrite <-Policy.external,<-len. apply halts;[apply hit|].
  exists 0,BottomWorld.bottom,t. split;[intros i lt;lia|auto].
Qed.
End Depth.

Print Assumptions depth.
Print Assumptions steps.
Print Assumptions erase.
Print Assumptions lengthen.
Print Assumptions translated.
Print Assumptions recover.
Print Assumptions hidden.
Print Assumptions blind.
Print Assumptions price.
Print Assumptions charges.
Print Assumptions ident_core.
Print Assumptions evaluate.
Print Assumptions replace.
Print Assumptions halts.
Print Assumptions path.
Print Assumptions closed.
