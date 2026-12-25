(** An open spine rejected by the guard still has an exact stopping
    cost. Its last (skipped) batch produces an applied variable, whose
    lookup uses one more level than the head of a closed answer. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping
  TypingLemmas PatternConfluence EnvDeclTheory.
From Joint Require Import Arrows WeakHead LabelledProgram ArrowReader
  ArrowMachine BottomWorld BottomView.
From Joint Require Reopen BottomRawInfer PolicyImage PolicyTrace DLeafSimple
  DLeafMachine DLeafRealize.
From Peel Require Strip.
From Beta Require Batch.
From Relay Require Diagonal Optimal GraphResult.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition fee y :=
  match y with
  | EApp _ _=>match fst (core_spine y []) with ELam _ _ _ _=>3 | _=>2 end
  | _=>1 end.
Definition finish y :=
  match core_spine y [] with
  | (ELam n bi a b,x::xs)=>core_beta (ELam n bi a b) (x::xs)
  | _=>y end.

Lemma rejected h args vs : Batch.guarded h args (length vs)=false ->
  exists x xs, core_beta_collect h args vs=core_apps (EBVar 0) (x::xs).
Proof.
  induction args as [|x xs ih] in h,vs|-*;[now destruct h|].
  destruct h;try discriminate.
  - cbn [Batch.guarded]. rewrite negb_false_iff,Nat.eqb_eq. intros ->.
    exists x,xs. rewrite Batch.neutral by reflexivity. now rewrite Optimal.out.
  - exact (ih h2 (x::vs)).
Qed.

Lemma binding g i xs : program g (core_apps (EBVar i) xs) ->
  exists A,nth_error (bound_context g) i=Some (Build_binding A None).
Proof.
  intros (k&p&t&sg&sc&eq).
  assert (s:core_spine (emit p t) []=(EBVar i,xs)).
  { rewrite <-eq,Batch.spine,app_nil_r. reflexivity. }
  destruct (@shape p t k sc []) as [(j&ys&lt&hit)|(n&bi&A&b&ys&hit)];[|congruence].
  rewrite s in hit. injection hit as -> _. now apply sg.
Qed.

Lemma skipped g n bi A b x xs :
  program g (core_apps (ELam n bi A b) (x::xs)) ->
  Batch.guarded b xs 1=false ->
  forall env ps f,core f env ps g (core_apps (ELam n bi A b) (x::xs))=
    if 3<=?f then Accept (core_beta (ELam n bi A b) (x::xs)) else Decline OutOfFuel.
Proof.
  intros pg no env ps [|f];[reflexivity|].
  rewrite apply_batch.
  destruct (ArrowReader.batch n bi A b x xs) as (z&step&path).
  pose proof (progress_scope pg (VRTC_head step path)) as ready.
  destruct (@rejected (ELam n bi A b) (x::xs) [] no) as (u&us&eq).
  change (core_beta (ELam n bi A b) (x::xs)=core_apps (EBVar 0) (u::us)) in eq.
  rewrite eq in ready|-*. destruct (@binding g 0 (u::us) ready) as (a&ok).
  destruct f as [|f];[reflexivity|]. rewrite (@core_neutral env ps g 0 a u us f ok).
  now destruct f.
Qed.

Lemma stop g e : program g e -> Batch.next e=None ->
  forall env ps f,core f env ps g e=
    if fee e<=?f then Accept (finish e) else Decline OutOfFuel.
Proof.
  intros (k&p&t&sg&sc&->) no env ps f.
  destruct t as [i|a u|t u].
  - destruct (sg i sc) as (ty&slot). destruct f as [|f];[reflexivity|].
    exact (@core_var env ps g i ty f slot).
  - now destruct f.
  - set (e:=EApp (emit p t) (emit p u)).
    change (Batch.next e=None) in no.
    change (core f env ps g e=if fee e<=?f then Accept (finish e) else Decline OutOfFuel).
    pose proof (@shape p (app t u) k sc []) as cases.
    change (emit p (app t u)) with e in cases.
    unfold fee,finish. unfold Batch.next in no.
    change (match core_spine e [] with
      | (ELam n bi A b,a::xs)=>if Batch.guarded b xs 1 then Some (core_beta (ELam n bi A b) (a::xs)) else None
      | _=>None end=None) in no.
    destruct cases as [(i&xs&lt&s)|(n&bi&A&b&xs&s)].
    + rewrite s. pose proof (Reopen.spine_rebuild s) as back.
      change (core_apps (EBVar i) xs=e) in back. destruct xs as [|x xs];[discriminate|].
      destruct (sg i lt) as (ty&slot).
      change (core f env ps g e=if 2<=?f then Accept e else Decline OutOfFuel).
      rewrite <-back. destruct f as [|f];[reflexivity|].
      rewrite (@core_neutral env ps g i ty x xs f slot). now destruct f.
    + rewrite s in no|-*. pose proof (Reopen.spine_rebuild s) as back.
      change (core_apps (ELam n bi A b) xs=e) in back.
      destruct xs as [|x xs];[discriminate|].
      destruct (Batch.guarded b xs 1) eqn:guard;[discriminate|].
      change (core f env ps g e=if 3<=?f then Accept (core_beta (ELam n bi A b) (x::xs)) else Decline OutOfFuel).
      rewrite <-back. apply skipped;[|exact guard]. rewrite back. now exists k,p,(app t u).
Qed.

Lemma advance g e z : program g e -> Batch.next e=Some z ->
  program g z /\ forall env ps f,core (S f) env ps g e=core f env ps g z.
Proof.
  intros (d&p&t&sg&sc&->).
  destruct t as [i|a t|t u];try discriminate.
  set (e:=EApp (emit p t) (emit p u)).
  change (match core_spine e [] with
    | (ELam n bi A b,a::xs)=>if Batch.guarded b xs 1 then Some (core_beta (ELam n bi A b) (a::xs)) else None
    | _=>None end=Some z -> program g z /\ forall env ps f,core (S f) env ps g e=core f env ps g z).
  destruct (core_spine e []) as [h xs] eqn:s.
  destruct h;try discriminate. destruct xs as [|x xs];[discriminate|].
  destruct (Batch.guarded h2 xs 1);[|discriminate]. injection 1 as <-.
  pose proof (Reopen.spine_rebuild s) as back.
  change (core_apps (ELam n b h1 h2) (x::xs)=e) in back.
  split.
  - destruct (ArrowReader.batch n b h1 h2 x xs) as (v&step&path).
    eapply progress_scope;[|exact (VRTC_head step path)]. rewrite back. now exists d,p,(app t u).
  - intros. rewrite <-back. apply apply_batch.
Qed.

Definition tail k e:= Strip.bare (Batch.reduce k e).
Definition stopped k e:=Batch.next (tail k e)=None.
Definition least k e:= Diagonal.stationary k e /\ forall m,Diagonal.stationary m e -> k<=m.

Lemma zero g e : program g e -> tail 0 e=e.
Proof. intros (d&p&[i|a t|t u]&_&_&->);reflexivity. Qed.

Lemma still k e : Batch.next e=None -> Batch.reduce k e=e.
Proof. intros no. destruct k;[reflexivity|]. cbn [Batch.reduce]. now rewrite no. Qed.

Lemma step_tail k e y : Batch.next e=Some y -> tail (S k) e=tail k y.
Proof. intro yes. unfold tail. now rewrite (@Diagonal.show_step k e y yes). Qed.

Lemma changed g e y : program g e -> Batch.next e=Some y ->
  Batch.reduce 1 e<>Batch.reduce 0 e.
Proof.
  intros (d&p&[i|a t|t u]&_&_&->) yes;try discriminate.
  rewrite (@Diagonal.show_step 0 _ _ yes). discriminate.
Qed.

Lemma adjacent g k e : program g e ->
  (Batch.reduce (S k) e=Batch.reduce k e <-> stopped k e).
Proof.
  induction k as [|k ih] in e|-*;intro pg.
  - unfold stopped. rewrite (@zero g e pg). destruct (Batch.next e) eqn:hit.
    + split;[intro eq;exfalso;exact (@changed g e e0 pg hit eq)|discriminate].
    + now rewrite (@still 1 e hit).
  - unfold stopped. destruct (Batch.next e) as [y|] eqn:hit.
    + rewrite (@step_tail k e y hit),(@Diagonal.show_step (S k) e y hit),
        (@Diagonal.show_step k e y hit).
      rewrite <-(ih y (proj1 (@advance g e y pg hit))). split;congruence.
    + unfold tail. rewrite !(@still _ e hit).
      change (e=e <-> Batch.next (tail 0 e)=None).
      rewrite (@zero g e pg). now split.
Qed.

Lemma shift k e y : Batch.next e=Some y ->
  (Diagonal.stationary (S k) e <-> Diagonal.stationary k y).
Proof.
  intro hit. split.
  - intros st m le. specialize (st (S m) (le_n_S _ _ le)).
    rewrite (@Diagonal.show_step m e y hit),(@Diagonal.show_step k e y hit) in st.
    now injection st.
  - intros st [|m] le;[lia|].
    rewrite (@Diagonal.show_step m e y hit),(@Diagonal.show_step k e y hit).
    f_equal. apply st. lia.
Qed.

Theorem station g k e : program g e -> (Diagonal.stationary k e <-> stopped k e).
Proof.
  intro pg. split;[intro st;apply (proj1 (@adjacent g k e pg));apply st;lia|].
  induction k as [|k ih] in e,pg|-*.
  - unfold stopped. rewrite (@zero g e pg). intros no m _. now apply still.
  - destruct (Batch.next e) as [y|] eqn:hit.
    + unfold stopped. rewrite (@step_tail k e y hit),(@shift k e y hit).
      exact (ih _ (proj1 (@advance _ _ _ pg hit))).
    + intros _ m _. now rewrite !(@still _ e hit).
Qed.

Lemma shift_least g k e y : program g e -> Batch.next e=Some y ->
  (least (S k) e <-> least k y).
Proof.
  intros pg hit. unfold least. rewrite (@shift k e y hit).
  split;intros [stable bound];split;try assumption.
  - intros m st. apply le_S_n. apply bound. now apply (@shift m e y hit).
  - intros [|m] st.
    + exfalso. apply (@changed g e y pg hit). apply st. lia.
    + apply le_n_S,bound. now apply (@shift m e y hit).
Qed.

Lemma moves p t z : Batch.next (emit p t)=Some z ->
  exists v,raw (emit p t) v /\ VRTClosure raw v z.
Proof.
  destruct t as [i|a t|t u];try discriminate.
  set (e:=EApp (emit p t) (emit p u)).
  change (match core_spine e [] with
    | (ELam n bi A b,a::xs)=>if Batch.guarded b xs 1 then Some (core_beta (ELam n bi A b) (a::xs)) else None
    | _=>None end=Some z -> exists v,raw e v /\ VRTClosure raw v z).
  destruct (core_spine e []) as [h xs] eqn:s.
  destruct h;try discriminate. destruct xs as [|x xs];[discriminate|].
  destruct (Batch.guarded h2 xs 1);[|discriminate]. injection 1 as <-.
  pose proof (Reopen.spine_rebuild s) as back.
  change (core_apps (ELam n b h1 h2) (x::xs)=e) in back.
  rewrite <-back. apply ArrowReader.batch.
Qed.

Theorem progress d t z : Arrows.scoped d t -> Batch.next (body t)=Some z ->
  exists u,z=body u /\ Arrows.scoped d u.
Proof.
  intros sc next. destruct (@moves bottom t z next) as (v&head&rest).
  destruct (proj1 (@raw_image bottom t z) (VRTC_head head rest)) as (u&path&eq).
  exists u. exact (conj eq (label_scope_steps sc path)).
Qed.

Lemma bounded p n t y : count n (emit p t) y ->
  (forall z,~raw y z) -> Diagonal.stationary n (emit p t).
Proof.
  revert t y. induction n as [n ih] using lt_wf_ind. intros t y.
  intros path norm. destruct (Batch.next (emit p t)) as [r|] eqn:hit.
  - destruct (@moves p t r hit) as (v&first&rest).
    destruct (proj1 (@raw_image p t r) (VRTC_head first rest)) as (u&_&->).
    inversion path as [|k start v' end' step steps];subst.
    + exfalso. eapply norm. exact first.
    + pose proof (raw_det first step) as <-.
      destruct (@residual _ _ rest k _ steps norm) as (m&le&rem).
      apply (@shift k _ _ hit).
      pose proof (ih m (le_n_S _ _ le) u _ rem norm) as small.
      intros j lt. rewrite (small k le). apply small. lia.
  - intros j _. now rewrite !(@still _ _ hit).
Qed.

Theorem bound d n t y : Arrows.scoped d t -> ticks n (forget t) y ->
  (forall z,~wh_step y z) -> Diagonal.stationary n (body t).
Proof.
  intros _ path norm.
  destruct (@ticks_count bottom n _ y path t eq_refl) as (u&->&counted).
  exact (@bounded bottom n t _ counted (proj2 (raw_normal bottom u) norm)).
Qed.

Lemma first g k e : program g e -> Diagonal.stationary k e ->
  exists m,m<=k /\ least m e.
Proof.
  intro pg. induction k as [|k ih];intro st.
  - exists 0. split;[lia|]. split;[assumption|intros;lia].
  - destruct (Batch.next (tail k e)) eqn:hit.
    + exists (S k). split;[lia|]. split;[assumption|].
      intros m first. destruct (Nat.lt_ge_cases k m) as [lt|le];[lia|].
      assert (early:Diagonal.stationary k e).
      { intros n h. rewrite (first k le). apply first. lia. }
      apply (@station g k e pg) in early. unfold stopped in early. congruence.
    + destruct (ih (proj2 (@station g k e pg) hit)) as (m&le&small).
      exists m. split;[lia|exact small].
Qed.

Definition cost k e:= k+fee (tail k e).
Definition result k e:= finish (tail k e).

Lemma core_exact g k e : program g e -> least k e ->
  forall env ps f,core f env ps g e=
    if cost k e<=?f then Accept (result k e) else Decline OutOfFuel.
Proof.
  induction k as [|k ih] in e|-*;intros pg minimal env ps f.
  - unfold cost,result. rewrite (@zero g e pg).
    pose proof (proj1 (@station g 0 e pg) (proj1 minimal)) as halted.
    unfold stopped in halted. rewrite (@zero g e pg) in halted.
    exact (@stop g e pg halted env ps f).
  - destruct (Batch.next e) as [y|] eqn:hit.
    + destruct (@advance g e y pg hit) as (ready&step).
      destruct f as [|f];[reflexivity|].
      unfold cost,result. rewrite (@step_tail k e y hit),step.
      exact (ih y ready (proj1 (@shift_least g k e y pg hit) minimal) env ps f).
    + exfalso. assert (st:Diagonal.stationary 0 e) by (intros m _;now apply still).
      pose proof (proj2 minimal 0 st). lia.
Qed.

Theorem exact g k e : program g e -> least k e ->
  forall env ps f,core_supported env e=true ->
    whnf f env ps g e=if cost k e<=?f then Accept (result k e) else Decline OutOfFuel.
Proof.
  intros pg minimal env ps f supported.
  rewrite (@public_core env ps g f e pg supported). exact (@core_exact g k e pg minimal env ps f).
Qed.

Theorem price k e : k+1<=cost k e /\ cost k e<=k+3.
Proof.
  unfold cost,fee. destruct (tail k e);try lia.
  match goal with |- context[fst ?x]=>destruct (fst x);lia end.
Qed.

Lemma scoped_some (t:tm tree) : exists k,forall n,k<=n -> Arrows.scoped n t.
Proof.
  induction t as [i|a t [k ih]|t [k it] u [m iu]].
  - exists (S i). intros n le. exact le.
  - exists k. intros n le. apply ih. lia.
  - exists (Nat.max k m). intros n le. split;[apply it|apply iu];lia.
Qed.

Lemma somewhere p t : exists g,program g (emit p t).
Proof.
  destruct (scoped_some t) as [k sc]. set (G:=repeat (leaf 0) k).
  exists (ctx G),(length G),p,t. split;[apply GraphResult.bindings|].
  split;[apply sc;unfold G;rewrite repeat_length;lia|reflexivity].
Qed.

Theorem arbitrary p t : Diagonal.stabilizes (emit p t) <-> wh_halts (forget t).
Proof.
  rewrite <-(@PolicyTrace.reaches p t). split.
  - intros [k st]. destruct (somewhere p t) as (g&pg).
    destruct (@first g k _ pg st) as (m&_&small). exists (result m (emit p t)).
    pose proof (@core_exact g m _ pg small [] [] (cost m (emit p t))) as run.
    rewrite Nat.leb_refl in run. exact (PolicyImage.sound pg run).
  - intros (y&path&norm). destruct (count_path path) as (n&steps).
    exists n. exact (@bounded p n t y steps norm).
Qed.

Theorem universal t d : Arrows.scoped d t ->
  (Diagonal.stabilizes (body t) <-> wh_halts (forget t)).
Proof. intro. exact (arbitrary bottom t). Qed.

Theorem typed_stops G t a : typed (DLeafSimple.compatible bit) G t a ->
  Diagonal.stabilizes (body t).
Proof.
  intro ty. apply (proj2 (arbitrary bottom t)). exact (@DLeafRealize.normal bit G t a ty).
Qed.

Print Assumptions rejected.
Print Assumptions binding.
Print Assumptions skipped.
Print Assumptions stop.
Print Assumptions advance.
Print Assumptions zero.
Print Assumptions still.
Print Assumptions step_tail.
Print Assumptions changed.
Print Assumptions adjacent.
Print Assumptions shift.
Print Assumptions station.
Print Assumptions shift_least.
Print Assumptions moves.
Print Assumptions progress.
Print Assumptions bounded.
Print Assumptions bound.
Print Assumptions first.
Print Assumptions core_exact.
Print Assumptions exact.
Print Assumptions price.
Print Assumptions scoped_some.
Print Assumptions somewhere.
Print Assumptions arbitrary.
Print Assumptions universal.
Print Assumptions typed_stops.
