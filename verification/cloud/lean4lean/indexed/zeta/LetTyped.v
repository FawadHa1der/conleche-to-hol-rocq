(** Uniform typed probes for let-bound forwarding. The semantic
    equations come from the translated history. Neither of the two
    older history readers can parse a nonempty source table. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations SemanticModel
  DeclarativeTyping TypingLemmas PatternConfluence EnvDeclTheory WhnfPolicy EagerPolicy.
From Joint Require Import Arrows BottomWorld BottomView BottomSelf
  CallReader PrefixMatchRead PrefixMatch PrefixMatchBridge PrefixMatchAlias
  PrefixMatchStream MotiveDeclHistory SeedTower ComposeData ComposeTable.
From Joint Require SingletonBridge LimitGate PrefixMatchDelta ComposeCert BottomAdmit.
From Joint Require Import ArrowMachine.
From Joint Require ComposePublic ComposeSwitch ComposeEquation.
From Front Require HeadScan HeadDecide.
From Bridge Require Double.
From Count Require Typed.
From Live Require Gates Boundaries.
From Peel Require Strip Hidden Mask Admission Cert Family.
From Slots Require Policy Envelope Implement.
From Forty Require JointPrice.
From Zeta Require LetGraph LetAdmit Sweep Reflect.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Lemma unparsed a j w : read_plain (LetGraph.item a j w)=None.
Proof.
  unfold read_plain. destruct (LimitGate.signature _);[|reflexivity].
  change (option_map (fun x=>VDDef (Build_VDefVal v x)) (read [] 0 (LetGraph.tagged a w))=None).
  unfold LetGraph.tagged. cbn [read]. now rewrite BottomAdmit.read_header.
Qed.

Lemma rejected a w gs : scan (LetGraph.rows a (w::gs))=None.
Proof.
  change (join (read_plain (LetGraph.item a (length gs) w)) (scan (LetGraph.rows a gs))=None).
  now rewrite unparsed.
Qed.

Theorem old a gs : certifiable (LetGraph.rows a gs) <-> gs=[].
Proof.
  split.
  - intros (tr & E & st). pose proof (parsed st) as hit.
    destruct gs as [|w gs];[reflexivity|]. rewrite rejected in hit. discriminate.
  - intros ->. exists [],venv_empty. exact PrefixMatchBridge.start.
Qed.

Theorem peeled a gs : (exists tr E,Cert.reader (LetGraph.rows a gs) tr E) <-> gs=[].
Proof.
  assert (eq:Strip.erase (LetGraph.rows a gs)=LetGraph.rows a gs).
  { unfold Strip.erase. induction gs as [|w gs ih];[reflexivity|].
    cbn [LetGraph.rows map]. now rewrite ih. }
  unfold Cert.reader. rewrite eq. apply old.
Qed.

Lemma sweep k a gs : Sweep.table (S k) (LetGraph.rows a gs)=Hidden.rows a gs.
Proof.
  unfold Sweep.table. induction gs as [|w gs ih];[reflexivity|].
  cbn [LetGraph.rows Hidden.rows map]. rewrite ih. now destruct k,w.
Qed.

Lemma one a gs : Sweep.table 1 (LetGraph.rows a gs)=Hidden.rows a gs.
Proof. apply sweep. Qed.

Theorem guide a gs : Sweep.guide 1 (LetGraph.rows a gs)=ComposeTable.table a gs.
Proof. unfold Sweep.guide. rewrite one. apply Hidden.recover. Qed.

Theorem cert k a gs :
  (exists tr E,Cert.reader (Sweep.table (S k) (LetGraph.rows a gs)) tr E) <-> valid gs.
Proof. rewrite sweep. apply Cert.cert. Qed.

Definition site b gs w f :=
  check_declarations f [] (LetGraph.inputs (D b) gs)=Accept (LetGraph.rows (D b) gs) /\
  check f (LetGraph.rows (D b) gs) [] empty_context (calls w (body (ident b))) (paint (D b))=Accept tt.

Lemma site_iff b gs w f : site b gs w f <-> Family.site b gs w f.
Proof. unfold site,Family.site. rewrite LetAdmit.site,Admission.site. reflexivity. Qed.

Theorem correspondence b gs w f :
  site b gs w f <->
  ComposePublic.charge b gs w<=f /\
  exists tr E,Cert.reader (Sweep.table 1 (LetGraph.rows (D b) gs)) tr E /\
    VHasType E 0 [] (ComposeCert.invoke w (VLam (A b) (VBVar 0))) (A (D b)).
Proof. rewrite site_iff,one. apply Family.correspondence. Qed.

Lemma blind a gs : Double.arity (LetGraph.rows a gs) 0.
Proof.
  induction gs as [|w gs ih];intros n u hit;[discriminate|].
  unfold HeadScan.read in hit. cbn [LetGraph.rows find_decl] in hit.
  destruct (name_eqb _ _);[discriminate|]. exact (ih n u hit).
Qed.

Definition instance gs j ds d :=
  let w:=[j] in
  length ds=d /\ site (leaf 0) gs w 2 /\
  forall b,
    let e:=LetGraph.rows (D b) gs in
    HeadDecide.decide (Sweep.guide 1 e) [index j]=Some (ds,[]) /\
    (forall f,site b gs w f <-> ComposePublic.charge b gs w<=f) /\
    (exists tr E, Cert.reader (Sweep.table 1 e) tr E /\
      VHasType E 0 [] (ComposeCert.invoke w (Typed.identity b)) (A (D b)) /\
      ComposeEquation.trace (D b) gs E [] d
        (ComposeCert.invoke w (Typed.identity b)) (Typed.identity b)) /\
    (forall mode fuel,whnf_method (checker_mode mode fuel e []) empty_context
      (calls w (body (ident b)))=
      if (Mask.fee d<=?fuel) && (d<?whnf_round_limit mode)
      then Accept (body (ident b)) else Decline OutOfFuel).

Definition together k n (P:nat->Prop) :=
  exists gs,length gs=n /\
    (forall b,let e:=LetGraph.rows (D b) gs in
      Double.arity e 0 /\ Double.arity (Sweep.guide 1 e) k) /\
    check_declarations 2 [] (LetGraph.inputs (D (leaf 0)) gs)=Accept (LetGraph.rows (D (leaf 0)) gs) /\
    forall d,P d -> exists j ds,instance gs j ds d.

Lemma method a gs v ds b mode fuel :
  HeadDecide.decide (Strip.erase (Hidden.rows a gs)) (map index v)=Some (ds,[]) ->
  whnf_method (checker_mode mode fuel (LetGraph.rows a gs) []) empty_context
    (calls v (body (ident b)))=
  whnf_method (checker_mode mode fuel (Hidden.rows a gs) []) empty_context
    (calls v (body (ident b))).
Proof.
  intro hit. rewrite <-Policy.external.
  rewrite <-(one a gs) in hit|-*.
  exact (@Reflect.exposed 1 _ _ _ mode [] empty_context _ fuel hit (ComposeSwitch.local_identity _ b)).
Qed.

Theorem same gs j ds d : instance gs j ds d <-> Family.instance gs j ds d.
Proof.
  unfold instance,Family.instance. cbv zeta. rewrite site_iff.
  split.
  - intros (len & batch & all). split;[exact len|]. split;[exact batch|]. intro b.
    specialize (all b). unfold Sweep.guide in all. rewrite one in all.
    destruct all as (hit & test & tr & run). split;[exact hit|].
    split;[intro f;rewrite <-site_iff;apply test|]. split;[exact tr|].
    intros mode fuel. rewrite <-(@method _ _ [j] _ b mode fuel hit). apply run.
  - intros (len & batch & all). split;[exact len|]. split;[exact batch|]. intro b.
    unfold Sweep.guide. rewrite one.
    destruct (all b) as (hit & test & tr & run). split;[exact hit|].
    split;[intro f;rewrite site_iff;apply test|]. split;[exact tr|].
    intros mode fuel. rewrite (@method _ _ [j] _ b mode fuel hit). apply run.
Qed.

Theorem shared k n P :
  together k n P <-> (forall d,P d -> 0<d) /\ Gates.fits k n P.
Proof.
  rewrite <-Family.shared.
  split;intros (gs & size & widths & checked & cover);exists gs;
    split;[exact size| |exact size|].
  - split.
    + intro b. split;[apply Hidden.hidden|]. rewrite <-one. exact (proj2 (widths b)).
    + split.
      * apply Admission.public. apply LetAdmit.public in checked. tauto.
      * intros d want. destruct (cover d want) as (j & ds & yes).
        exists j,ds. now apply same.
  - split.
    + intro b. split;[apply blind|]. unfold Sweep.guide. rewrite one. exact (proj2 (widths b)).
    + split.
      * apply LetAdmit.public. apply Admission.public in checked. tauto.
      * intros d want. destruct (cover d want) as (j & ds & yes).
        exists j,ds. now apply same.
Qed.

Theorem forty c :
  (exists gs,Implement.expense gs<=c /\ length gs=19 /\
    forall d,Boundaries.targets d -> exists j ds,instance gs j ds d) <-> 40<=c.
Proof.
  rewrite <-JointPrice.typed. unfold JointPrice.certified.
  split;intros (gs & cost & size & cover);exists gs;
    split;[exact cost| |exact cost|];split;[exact size| |exact size|];
    intros d hit;destruct (cover d hit) as (j & ds & yes);exists j,ds;now apply same.
Qed.

(** A single trace for a whole word, including the empty query. *)
Theorem word gs v : valid gs -> below (length gs) v ->
  let d:=pay (scores gs) v in
  exists ds,length ds=d /\ forall b,let env:=LetGraph.rows (D b) gs in
  Double.arity env 0 /\ HeadDecide.decide (Sweep.guide 1 env) (map index v)=Some (ds,[]) /\
  site b gs v (ComposePublic.charge b gs v) /\
  (exists tr E,Cert.reader (Sweep.table 1 env) tr E /\
    VHasType E 0 [] (ComposeCert.invoke v (Typed.identity b)) (A (D b)) /\
    ComposeEquation.trace (D b) gs E [] d (ComposeCert.invoke v (Typed.identity b)) (Typed.identity b)) /\
  (forall mode f,whnf_method (checker_mode mode f env []) empty_context
    (calls v (body (ident b)))=
    if (Mask.fee d<=?f) && (d<?whnf_round_limit mode)
    then Accept (body (ident b)) else Decline OutOfFuel).
Proof.
  intros ok vis d. destruct (@Envelope.realize gs v ok vis) as (ds & len & every).
  exists ds. split;[exact len|]. intro b.
  destruct (every b) as (_ & hit & checked & trace & eval).
  cbv zeta. unfold Sweep.guide. rewrite one,site_iff.
  split;[apply blind|]. split;[exact hit|]. split;[exact checked|]. split;[exact trace|].
  intros mode f. rewrite (@method _ _ _ _ b mode f hit). exact (eval mode f).
Qed.

Print Assumptions unparsed.
Print Assumptions rejected.
Print Assumptions old.
Print Assumptions peeled.
Print Assumptions sweep.
Print Assumptions one.
Print Assumptions guide.
Print Assumptions cert.
Print Assumptions site_iff.
Print Assumptions correspondence.
Print Assumptions blind.
Print Assumptions method.
Print Assumptions same.
Print Assumptions shared.
Print Assumptions forty.
Print Assumptions word.
