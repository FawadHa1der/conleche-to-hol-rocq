(** Chronology, arbitrary admitted batches, and incremental head
    expansion on the actual LeanPort environment. *)
From Stdlib Require Import List Arith Lia NArith.
From LeanPort Require Import Syntax Checker Declarations.
From Front Require Import HeadScan HeadPath HeadDecide.
From Front Require HeadStep HeadResult HeadDecision HeadPump.
From Bridge Require Import Chronology.
From Bridge Require RankPaths.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Lemma decrease env : ordered env -> RankPaths.decreases env (stamp env).
Proof. intros ord n u hit x m. exact (proj1 (@forwarding env ord n u hit x m)). Qed.

Lemma closure env : ordered env -> RankPaths.closed env.
Proof. intros ord n u hit x m. exact (proj2 (@forwarding env ord n u hit x m)). Qed.

Theorem finite env w : ordered env -> exists ds r,decide env w=Some (ds,r).
Proof. intro ord. exact (@RankPaths.finite env _ w (decrease ord)). Qed.

(** Every expanded or remaining name is either from the query itself
    or an earlier declaration reached through a query name. In
    particular an absent name must have been supplied by the query. *)
Theorem origin env w ds r : ordered env -> path env w ds r ->
  forall x,In x (ds++r) -> In x w \/ exists n,In n w /\ prior env n x.
Proof.
  intros ord run. induction run as [w|n t u ds r get sub ih];intros x m.
  - now left.
  - destruct m as [<-|m];[left;now left|].
    destruct (ih x m) as [member|(y & member & lt & existsX)].
    + apply in_app_or in member as [inside|tail].
      * right. exists n. split;[now left|exact (@forwarding env ord n u get x inside)].
      * left. now right.
    + right. apply in_app_or in member as [inside|tail].
      * exists n. split;[now left|]. split;[|assumption].
        exact (Nat.lt_trans _ _ _ lt (@decrease env ord n u get y inside)).
      * exists y. split;[now right|now split].
Qed.

Theorem public f rs env w : check_declarations f [] rs=Accept env ->
  exists ds r,decide env w=Some (ds,r) /\
    forall x,In x (ds++r) -> find_decl x env=None -> In x w.
Proof.
  intro ok. pose proof (@chronological f rs env ok) as ord.
  destruct (@finite env w ord) as (ds & r & hit).
  exists ds,r. split;[exact hit|]. apply HeadDecision.finite_iff in hit as [route _].
  exact (@RankPaths.origin env w ds r (closure ord) route).
Qed.

Section Extension.
Variables (f:nat) (env:environment) (rs:list input_decl) (out:environment).
Hypothesis ok:check_declarations f env rs=Accept out.

Lemma keep n : present env n -> read out n=read env n.
Proof.
  unfold present,read. destruct (find_decl n env) as [d|] eqn:get.
  - intros _. now rewrite (proj1 (@earlier f env rs out ok n d get)).
  - contradiction.
Qed.

(** The already expanded part of a path can be replayed even when
    neither the original table nor the query has been certified. *)
Lemma carry w ds r : path env w ds r -> path out w ds r.
Proof.
  induction 1 as [w|n t u ds r get sub ih];[constructor|].
  eapply move;[|exact ih]. rewrite keep;[exact get|].
  unfold present. intro no. unfold read in get. rewrite no in get. discriminate.
Qed.

Theorem update w ds r : decide env w=Some (ds,r) ->
  decide out w=option_map (fun p=>(ds++fst p,snd p)) (decide out r).
Proof.
  rewrite HeadDecision.finite_iff. intros [route _]. apply carry in route.
  destruct (decide out r) as [[es v]|] eqn:next.
  - apply HeadDecision.finite_iff in next as [sub last].
    apply HeadDecision.finite_iff. split;[exact (HeadPump.chain route sub)|assumption].
  - apply (proj1 (HeadDecision.exact out r None)) in next. apply (proj2 (HeadDecision.exact out w None)).
    exact (HeadPump.before route next).
Qed.

Theorem unchanged w ds r : decide env w=Some (ds,r) ->
  (decide out w=Some (ds,r) <-> final out r).
Proof.
  rewrite !HeadDecision.finite_iff. intros [route _]. split;[tauto|intro last].
  now split;[apply carry|].
Qed.

Theorem changed w ds r : decide env w=Some (ds,r) ->
  (decide out w<>Some (ds,r) <-> exists n t u,
    r=n::t /\ find_decl n env=None /\ read out n=Some (Forward u)).
Proof.
  intro hit. rewrite (@unchanged _ _ _ hit).
  apply HeadDecision.finite_iff in hit as [_ last].
  destruct r as [|n t].
  - split;[now intros no;exfalso;apply no|intros (? & ? & ? & bad & _);discriminate].
  - cbn [final] in *. split.
    + destruct (read out n) as [[| |u]|] eqn:new;try (intro no;exfalso;apply no;exact I).
      intros _. exists n,t,u. split;[reflexivity|]. split;[|assumption].
      destruct (find_decl n env) as [d|] eqn:get;[|reflexivity].
      rewrite (@keep n ltac:(unfold present;congruence)) in new. rewrite new in last. contradiction.
    + intros (i & v & u & eq & _ & get). injection eq as -> ->. now rewrite get.
Qed.

Theorem grows w ds r : ordered env -> decide env w=Some (ds,r) ->
  decide out w<>Some (ds,r) ->
  exists n t u es v,r=n::t /\ find_decl n env=None /\ In n w /\
    read out n=Some (Forward u) /\ decide out w=Some (ds++n::es,v).
Proof.
  intros ord hit moved. destruct (proj1 (@changed _ _ _ hit) moved) as (n & t & u & -> & no & get).
  pose proof (@extend f env rs out ok ord) as newer.
  destruct (@finite out (u++t) newer) as (es & v & next).
  apply HeadDecision.finite_iff in next as [sub last].
  apply HeadDecision.finite_iff in hit as [route _].
  exists n,t,u,es,v. split;[reflexivity|]. split;[assumption|]. split.
  - refine (@RankPaths.origin env w ds _ (closure ord) route n _ no).
    apply in_or_app. right. now left.
  - split;[assumption|]. apply HeadDecision.finite_iff. split;[|assumption].
    refine (HeadPump.chain (carry route) _). eapply move;eassumption.
Qed.

Lemma spent w m ds : scan env m w=Some (ds,Spent) -> scan out m w=Some (ds,Spent).
Proof.
  induction m as [|k ih] in w,ds|-*;[trivial|].
  destruct w as [|n t];[discriminate|]. cbn [scan].
  destruct (read env n) as [[| |u]|] eqn:get;try discriminate.
  rewrite (@keep n ltac:(unfold present;intro no;unfold read in get;rewrite no in get;discriminate)),get.
  destruct (scan env k (u++t)) as [[es z]|] eqn:run;[|discriminate].
  intro yes. injection yes as <- ->. now rewrite (ih _ _ run).
Qed.

Theorem infinite w : decide env w=None -> decide out w=None.
Proof.
  rewrite !HeadDecision.infinite_iff. intros loop k. destruct (loop k) as [ds hit].
  exists ds. exact (@spent w k ds hit).
Qed.
End Extension.

Definition resolved env r :=
  match r:list name with
  | []=>True
  | n::_=>read env n=Some Terminal \/ read env n=None
  end.

Theorem known env w : ordered env -> (forall x,In x w -> present env x) ->
  exists ds r,decide env w=Some (ds,r) /\ resolved env r /\
    (forall x,In x (ds++r) -> present env x) /\
    forall f rs out,check_declarations f env rs=Accept out ->
      decide out w=Some (ds,r) /\ HeadResult.stop out r=HeadResult.stop env r.
Proof.
  intros ord all. pose proof (closure ord) as cl.
  destruct (@finite env w ord) as (ds & r & hit).
  pose proof (@RankPaths.known env w ds r cl hit all) as seen.
  exists ds,r. split;[assumption|]. split.
  - destruct r as [|n t];[exact I|]. exact (@RankPaths.endpoint env w ds n t cl hit all).
  - split;[assumption|]. intros f rs out ok. split.
    + refine (@RankPaths.preserve env w ds r cl hit all out _).
      intros n d get. exact (proj1 (@earlier f env rs out ok n d get)).
    + destruct r as [|n t];[reflexivity|]. cbn [HeadResult.stop].
      rewrite (@keep f env rs out ok n);[reflexivity|]. apply seen. apply in_or_app. right. now left.
Qed.

Theorem checked_call f rs env w k ps g x ty :
  check_declarations f [] rs=Accept env ->
  check k env ps g (wrap w x) ty=Accept tt ->
  exists ds r,decide env w=Some (ds,r) /\ resolved env r /\
    (forall n,In n (ds++r) -> present env n) /\
    forall h more out,check_declarations h env more=Accept out ->
      decide out w=Some (ds,r) /\ HeadResult.stop out r=HeadResult.stop env r.
Proof.
  intros batch query. apply (@known env w (@chronological f rs env batch)).
  exact (@references _ w x (@checked k env ps g _ ty tt query)).
Qed.

Print Assumptions decrease.
Print Assumptions closure.
Print Assumptions finite.
Print Assumptions origin.
Print Assumptions public.
Print Assumptions keep.
Print Assumptions carry.
Print Assumptions update.
Print Assumptions unchanged.
Print Assumptions changed.
Print Assumptions grows.
Print Assumptions spent.
Print Assumptions infinite.
Print Assumptions known.
Print Assumptions checked_call.

(** From the empty table, adding a first hit can change the trace
    itself or merely the interpretation of an unchanged endpoint.
    The original query is untyped because its head is missing. *)
Section Controls.
Definition n:=NameNum NameAnon 42.
Definition p:=ESort LZero.
Definition a:=ESort (LSucc LZero).
Definition ty:=EPi NameAnon BDefault a a.
Definition id:=ELam NameAnon BDefault a (EBVar 0).
Definition e:=wrap [n] p.
Definition ax:=[HeadStep.row n ty HintOpaque None].
Definition fn:=[HeadStep.row n ty HintOpaque (Some id)].
Example before :
  decide [] [n]=Some ([],[n]) /\ HeadResult.stop [] [n]=Some (Missing n) /\
  whnf 3 [] [] empty_context e=Reject UnknownConstant /\
  check 6 [] [] empty_context e a=Reject UnknownConstant.
Proof. vm_compute. repeat split. Qed.

Example same_trace :
  check_declarations 6 [] [InputAxiom n [] ty false]=Accept ax /\
  decide ax [n]=Some ([],[n]) /\ HeadResult.stop ax [n]=Some (Held n []) /\
  whnf 3 ax [] empty_context e=Accept e /\
  check 6 ax [] empty_context e a=Accept tt.
Proof. vm_compute. repeat split. Qed.

Example changed_trace :
  check_declarations 6 [] [InputDefinition HintOpaque n [] ty id InputSafe]=Accept fn /\
  decide fn [n]=Some ([n],[]) /\
  whnf 3 fn [] empty_context e=Accept p /\
  check 6 fn [] empty_context e a=Accept tt.
Proof. vm_compute. repeat split. Qed.
End Controls.

Print Assumptions before.
Print Assumptions same_trace.
Print Assumptions changed_trace.
