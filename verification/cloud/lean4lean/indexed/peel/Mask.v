(** Adding a tag to every generated body hides every relay from
    the old arity measure. For the peeled arity the full spectrum
    is attained even under that extra restriction. *)
From Stdlib Require Import List Arith Bool Lia NArith.
From LeanPort Require Import Syntax Checker Declarations EagerPolicy WhnfPolicy.
From Joint Require Import Arrows BottomView BottomSelf SeedTower ComposeData
  ComposeTable ArrowMachine.
From Joint Require ComposeAdmit ComposeSwitch.
From Front Require Import HeadScan HeadPath HeadDecide.
From Front Require HeadDecision.
From Bridge Require Double.
From Count Require Spectrum Generate.
From Live Require Gates Install Needed Arity.
From Peel Require Strip Lookup Charge Hidden Expose.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition realizes k n (P:nat->Prop) :=
  exists f rs env,check_declarations f [] rs=Accept env /\
    length env=n /\ Double.arity env 0 /\ Double.arity (Strip.erase env) k /\
    forall d,P d -> Spectrum.realizes (Strip.erase env) d.

Theorem necessary k n (P:nat->Prop) f rs env : check_declarations f [] rs=Accept env ->
  length env=n -> Double.arity (Strip.erase env) k ->
  (forall d,P d -> Spectrum.realizes (Strip.erase env) d) -> Gates.fits k n P.
Proof.
  intros ok size width cover.
  destruct (@Needed.necessary _ _ (@Lookup.admitted _ _ _ ok) width) as (s&good&len&all).
  unfold Strip.erase in len. rewrite length_map,size in len.
  exists s. split;[assumption|]. split;[assumption|]. intros d p.
  destruct (cover d p) as (n'&ds&r&hit&<-). exact (all _ _ _ hit).
Qed.

Theorem exact k n P : realizes k n P <-> Gates.fits k n P.
Proof.
  split.
  - intros (f&rs&env&ok&size&_&width&all).
    exact (@necessary k n P f rs env ok size width all).
  - intro fit. destruct (@Install.generate k n P fit) as (gs & good & size & _ & width & reps).
    exists (ComposeAdmit.limit Double.base gs),(Hidden.inputs Double.base gs),(Hidden.rows Double.base gs).
    split;[apply Hidden.public;[exact (proj1 good)|lia]|].
    rewrite Hidden.size,Hidden.recover. split;[exact size|]. split;[apply Hidden.hidden|].
    split;[exact width|]. intros d hit.
    destruct (@Install.query k gs d good (reps _ hit)) as (x&ds&r&route&len&_).
    exists x,ds,r. auto.
Qed.

Corollary invariant k n P : realizes k n P <-> Arity.jointly k n P.
Proof. rewrite exact,Arity.exact. reflexivity. Qed.

Lemma depth a gs n u : read (Strip.erase (Hidden.rows a gs)) n=Some (Forward u) ->
  Strip.depth (Hidden.rows a gs) n=1.
Proof.
  rewrite Hidden.recover. unfold read,Strip.depth.
  induction gs as [|w gs ih];[discriminate|].
  cbn [Hidden.rows table find_decl].
  change (decl_name (Hidden.item a (length gs) w)) with (index (length gs)).
  change (decl_name (node a (length gs) w)) with (index (length gs)).
  destruct (name_eqb _ _);[intro;destruct w;reflexivity|exact ih].
Qed.

Lemma charges a gs w ds r : path (Strip.erase (Hidden.rows a gs)) w ds r ->
  let e:=Hidden.rows a gs in
  (Charge.high e ds,Charge.prior e ds,Charge.final_depth e ds)=
  match ds with []=>(0,0,0) | [_]=>(3,0,1) | _=>(3,3,1) end.
Proof.
  induction 1 as [|k t u ds r hit sub ih];[reflexivity|].
  pose proof (@depth a gs k u hit) as one.
  destruct ds as [|j ds].
  - change ((Charge.high (Hidden.rows a gs) [k],0,Strip.depth (Hidden.rows a gs) k)=(3,0,1)).
    cbn [Charge.high]. now rewrite one.
  - cbv zeta in ih |- *. rewrite Charge.shorter,Charge.final_more.
    set (e:=Hidden.rows a gs) in *.
    change (Charge.high e (k::j::ds)) with (Nat.max (Strip.depth e k+2) (Charge.high e (j::ds))).
    rewrite one.
    generalize dependent (Charge.high e (j::ds)). generalize dependent (Charge.prior e (j::ds)).
    generalize dependent (Charge.final_depth e (j::ds)).
    destruct ds;intros q p l eq;injection eq as -> -> ->;reflexivity.
Qed.

Lemma tuple a b c x y z : ((a,b,c):nat*nat*nat)=(x,y,z) -> b=y /\ c=z.
Proof. intros [= -> -> ->]. auto. Qed.

Definition fee d := match d with 0=>1 | 1=>3 | _=>4 end.

Theorem evaluate a gs w ds b mode f :
  decide (Strip.erase (Hidden.rows a gs)) w=Some (ds,[]) ->
  whnf_method (checker_mode mode f (Hidden.rows a gs) []) empty_context
    (wrap w (body (ident b)))=
    if (fee (length ds)<=?f) && (length ds<?whnf_round_limit mode)
    then Accept (body (ident b)) else Decline OutOfFuel.
Proof.
  intro hit. apply HeadDecision.finite_iff in hit as [route _].
  pose proof (@charges _ _ _ _ _ route) as pay.
  destruct f as [|f];[now destruct ds as [|k [|j ds]]|].
  rewrite (@Expose.method mode _ [] empty_context _ w ds f (ComposeSwitch.local_identity _ b) route).
  unfold Expose.answer. destruct ds as [|k [|j ds]].
  - reflexivity.
  - destruct (@tuple _ _ _ _ _ _ pay) as [p h]. rewrite p,h.
    destruct (length [k]<?whnf_round_limit mode), f as [|[|f]];reflexivity.
  - destruct (@tuple _ _ _ _ _ _ pay) as [p h]. rewrite p,h.
    destruct (length (k::j::ds)<?whnf_round_limit mode), f as [|[|[|f]]];reflexivity.
Qed.

Print Assumptions necessary.
Print Assumptions exact.
Print Assumptions invariant.
Print Assumptions depth.
Print Assumptions charges.
Print Assumptions tuple.
Print Assumptions evaluate.
