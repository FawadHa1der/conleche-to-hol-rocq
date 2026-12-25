(** Extend the raw observation test strictly. A suspended result records
    the uninstantiated expression and the complete untouched suffix.
    Only the final beta round can still be missing here. *)
From Stdlib Require Import List Arith Lia Bool NArith.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy SemanticModel.
From Joint Require Import Arrows Universal WeakHead LabelledProgram ArrowReader
  ArrowMachine BottomView PrefixMatchAlias SeedTower ComposeData.
From Joint Require PolicyImage PolicyTrace BottomRawInfer Reduction Scott.
From Front Require Import HeadScan HeadStep HeadPath HeadDecide.
From Bridge Require Observe Fast CostTable Release Admitted Chronology Stable.
From Live Require Suspend.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Inductive observation :=
| Known (prior:Observe.observation)
| Pause (beta:bool) (body:expr) (tail:list name).
Definition extra env r beta :=
  match r with
  | []=>None
  | n::t=>option_map (fun y=>Pause beta y t) (Suspend.peek env n)
  end.
Definition inspect env r fits beta :=
  match Observe.inspect env fits r with
  | Some o=>Some (Known o)
  | None=>extra env r beta end.
Definition classify env w :=
  match decide env w with
  | None=>Some (Known Observe.Fail)
  | Some (ds,r)=>inspect env r (length ds<?normal_whnf_rounds)
                               (S (length ds)<?normal_whnf_rounds)
  end.
Definition run env w :=
  let '(d,r):=CostTable.plan (CostTable.table env) w in
  inspect env r (N.ltb d 100000) (N.ltb (N.succ d) 100000).

Theorem fast env w : Chronology.ordered env -> run env w=classify env w.
Proof.
  intro ord. destruct (@CostTable.realize env w ord) as (ds & r & hit & price).
  unfold run,classify. rewrite hit,price,<-Nat2N.inj_succ,!Fast.budget. reflexivity.
Qed.
Theorem known env w o : Observe.classify env w=Some o -> classify env w=Some (Known o).
Proof.
  unfold Observe.classify,classify. destruct (decide env w) as [[ds r]|].
  - intro old. unfold inspect. now rewrite old.
  - now intros [= <-].
Qed.

Lemma cases env w :
  (exists o,Observe.classify env w=Some o /\ classify env w=Some (Known o)) \/
  (Observe.classify env w=None /\ exists ds n t,
   decide env w=Some (ds,n::t) /\ length ds<normal_whnf_rounds /\ read env n=None /\
   classify env w=option_map (fun y=>Pause (S (length ds)<?normal_whnf_rounds) y t)
                                (Suspend.peek env n)).
Proof.
  destruct (Observe.classify env w) as [o|] eqn:old.
  - left. exists o. split;[reflexivity|now apply known].
  - right. split;[reflexivity|].
    destruct (proj1 (Observe.boundary env w) old) as (ds & n & t & hit & fits & get).
    exists ds,n,t. repeat split;try assumption.
    unfold classify,inspect. unfold Observe.classify in old. now rewrite hit in *;rewrite old.
Qed.

Theorem boundary env w : classify env w=None <->
  exists ds n t,decide env w=Some (ds,n::t) /\ length ds<normal_whnf_rounds /\
                read env n=None /\ Suspend.peek env n=None.
Proof.
  split.
  - destruct (cases env w) as [(o & _ & ->)|(_ & ds & n & t & hit & lt & get & ->)];
      [discriminate|]. destruct (Suspend.peek env n) eqn:no;[discriminate|].
    intro. exists ds,n,t. auto.
  - intros (ds & n & t & hit & lt & get & no).
    unfold classify,inspect. rewrite hit. unfold Observe.inspect.
    rewrite (proj2 (Nat.ltb_lt _ _) lt),get. unfold extra. now rewrite no.
Qed.

Definition result_at o x y :=
  match o with
  | Known prior=>Observe.result_at prior x y
  | Pause beta z t=>beta=true /\ y=instantiate_many z [wrap t x] end.

Theorem outputs env w o ps g x y :
  classify env w=Some o -> program g x -> core_supported env x=true ->
  ((exists f,whnf f env ps g (wrap w x)=Accept y) <-> result_at o x y).
Proof.
  intros c pg ok. destruct (cases env w) as [(prior & old & eq)|(_ & ds & n & t & hit & lt & get & eq)].
  - rewrite eq in c. injection c as <-. exact (@Observe.outputs env w prior ps g x y old pg ok).
  - rewrite eq in c. destruct (Suspend.peek env n) as [z|] eqn:yes;[|discriminate].
    injection c as <-. cbn [result_at]. split.
    + intros [f h]. rewrite (@Suspend.public env w ds n t z x f ps g hit yes
        (Release.local_safe pg) ok) in h. unfold Suspend.answer in h.
      destruct (_<?_),(_<=?_);try discriminate;injection h as <-;auto.
    + intros [room ->]. exists 3.
      rewrite (@Suspend.public env w ds n t z x 3 ps g hit yes (Release.local_safe pg) ok).
      unfold Suspend.answer. rewrite room. now destruct ds.
Qed.

Definition predicts o (P:Prop) :=
  match o with Known prior=>Observe.predicts prior P | Pause beta _ _=>beta=true end.
Theorem halts env w o ps g p t :
  classify env w=Some o -> program g (emit p t) -> core_supported env (emit p t)=true ->
  ((exists f y,whnf f env ps g (wrap w (emit p t))=Accept y) <->
    predicts o (wh_halts (forget t))).
Proof.
  intros c pg ok.
  transitivity (exists y,result_at o (emit p t) y).
  - split.
    + intros (f & y & yes). exists y. apply (@outputs env w o ps g _ y c pg ok). now exists f.
    + intros [y result]. destruct (proj2 (@outputs env w o ps g _ y c pg ok) result) as [f yes].
      now exists f,y.
  - destruct o as [[|n u|]|beta z u];cbn [predicts result_at Observe.predicts Observe.result_at].
    + apply PolicyTrace.reaches.
    + split;[auto|intro;eexists;reflexivity].
    + firstorder.
    + split;[intros [y [h _]];exact h|intro h;eexists;split;[exact h|reflexivity]].
Qed.

Section Probes.
Variables (env:environment) (w:list name) (colour:tm unit->tm Arrows.tree).
Hypothesis erase:forall t,forget (colour t)=t.

Lemma observes o : classify env w=Some o ->
  forall t,Arrows.scoped 0 t ->
    (Observe.succeeds env w colour t <-> predicts o (wh_halts t)).
Proof.
  intros c t sc. assert (pg:program empty_context (body (colour t))).
  { exists 0,BottomWorld.bottom,(colour t). split;[intros i lt;lia|]. split;[|reflexivity].
    apply (proj1 (scoped_label (fun _=>tt) (colour t) 0)).
    change (Arrows.scoped 0 (forget (colour t))). now rewrite erase. }
  unfold Observe.succeeds,body.
  rewrite (@halts env w o [] empty_context BottomWorld.bottom (colour t) c pg
    (BottomRawInfer.support env (colour t))). now rewrite erase.
Qed.

Theorem probes o : classify env w=Some o ->
  (Observe.reflects env w colour <-> Observe.separates env w colour) /\
  (Observe.separates env w colour <-> o=Known Observe.Pass).
Proof.
  intro c. assert (id:Arrows.scoped 0 Reduction.identity) by (cbn;lia).
  assert (loop:Arrows.scoped 0 Reduction.omega) by (cbn;lia).
  assert (test:Observe.separates env w colour <-> o=Known Observe.Pass).
  { unfold Observe.separates. rewrite (observes c id),(observes c loop).
    pose proof Scott.identity_halts. pose proof Scott.omega_never.
    destruct o as [[| |]|];cbn [predicts Observe.predicts];intuition discriminate. }
  split;[|assumption]. split.
  - intro all. unfold Observe.separates. rewrite (all _ id),(all _ loop).
    exact (conj Scott.identity_halts Scott.omega_never).
  - intro sep. apply test in sep. subst o. intros t sc. now apply (observes c).
Qed.

Theorem exact :
  classify env w=Some (Known Observe.Pass) <->
  classify env w<>None /\ Observe.reflects env w colour.
Proof.
  split.
  - intro yes. split;[congruence|]. now rewrite (proj1 (probes yes)),(proj2 (probes yes)).
  - intros [c reflects']. destruct (classify env w) as [o|] eqn:hit;[|contradiction].
    rewrite (proj1 (probes hit)),(proj2 (probes hit)) in reflects'. now subst o.
Qed.
End Probes.

(** Once a suspended head is present, extension stability does not
    need the query, the payload or even the initial environment to
    be typed. The suffix may refer to genuinely missing names. *)
Theorem stable env w ds n t y h more out :
  decide env w=Some (ds,n::t) -> Suspend.peek env n=Some y ->
  check_declarations h env more=Accept out ->
  decide out w=Some (ds,n::t) /\ Suspend.peek out n=Some y /\
  forall mode fuel us vs ctx ctx' x, safe x ->
    whnf_method (checker_mode mode fuel env us) ctx (wrap w x)=
    whnf_method (checker_mode mode fuel out vs) ctx' (wrap w x).
Proof.
  intros hit get ok. pose proof (@Suspend.extend env n y h more out ok get) as keep.
  assert (same:decide out w=Some (ds,n::t)).
  { apply (proj2 (@Admitted.unchanged h env more out ok w ds _ hit)).
    cbn [final]. now rewrite (proj1 (@Suspend.expose out n y keep)). }
  split;[assumption|]. split;[assumption|]. intros mode fuel us vs ctx ctx' x guard.
  rewrite (@Suspend.method mode env us ctx w ds n t y x fuel hit get guard).
  now rewrite (@Suspend.method mode out vs ctx' w ds n t y x fuel same keep guard).
Qed.

Theorem checked f rs env w k ps g x ty :
  check_declarations f [] rs=Accept env ->
  check k env ps g (wrap w x) ty=Accept tt -> run env w<>None ->
  forall h more out,check_declarations h env more=Accept out ->
  forall fuel us vs ctx t,program ctx (body t) ->
    whnf fuel env us ctx (wrap w (body t))=whnf fuel out vs ctx (wrap w (body t)).
Proof.
  intros batch call ready h more out ok fuel us vs ctx t pg.
  pose proof (@Chronology.chronological f rs env batch) as ord.
  rewrite fast in ready by exact ord.
  destruct (cases env w) as [(o & old & _)|(_ & ds & n & u & hit & lt & _ & eq)].
  - refine (@Stable.checked f rs env w k ps g x ty batch call _ h more out ok fuel us vs ctx t pg).
    rewrite Fast.exact,old by assumption. discriminate.
  - rewrite eq in ready. destruct (Suspend.peek env n) as [y|] eqn:get;[|contradiction].
    destruct (@stable env w ds n u y h more out hit get ok) as (same & keep & _).
    pose proof (Release.local_safe pg) as guard.
    rewrite (@Suspend.public env w ds n u y _ fuel us ctx hit get guard
      (BottomRawInfer.support env t)).
    now rewrite (@Suspend.public out w ds n u y _ fuel vs ctx same keep guard
      (BottomRawInfer.support out t)).
Qed.

Print Assumptions fast.
Print Assumptions known.
Print Assumptions cases.
Print Assumptions boundary.
Print Assumptions outputs.
Print Assumptions halts.
Print Assumptions observes.
Print Assumptions probes.
Print Assumptions exact.
Print Assumptions stable.
Print Assumptions checked.
