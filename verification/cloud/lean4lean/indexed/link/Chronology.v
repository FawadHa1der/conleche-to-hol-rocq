(** Explicit dependencies of successful declarations are strictly
    earlier. No forwarding grammar or common domain is assumed.
    This concerns written constant references and projection owners.
    Literal elaboration and internal checker lookups are separate. *)
From Stdlib Require Import List Bool Arith Lia.
From LeanPort Require Import Syntax Checker Declarations.
From Front Require Import HeadScan.
From Front Require HeadStep.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Fixpoint uses (P:name->Prop) e :=
  match e with
  | EConst n _=>P n
  | EApp a b | ELam _ _ a b | EPi _ _ a b=>uses P a /\ uses P b
  | ELet _ t v b _=>uses P t /\ uses P v /\ uses P b
  | EProj n _ v=>P n /\ uses P v
  | EMData v=>uses P v
  | _=>True
  end.

Definition present env n := find_decl n env<>None.
Definition covered P d := uses P (decl_type d) /\
  match decl_value d with Some b=>uses P b | None=>True end.

Lemma monotone (P Q:name->Prop) e :
  (forall n,P n -> Q n) -> uses P e -> uses Q e.
Proof.
  intro imp. induction e;cbn [uses];tauto || intuition auto.
Qed.
Lemma transport (P Q:name->Prop) d :
  (forall n,P n -> Q n) -> covered P d -> covered Q d.
Proof.
  intros imp [ty body]. split;[exact (@monotone P Q _ imp ty)|].
  destruct (decl_value d);[exact (@monotone P Q _ imp body)|exact I].
Qed.

Lemma bind_ok A B (x:result A) (f:A->result B) b :
  bind x f=Accept b -> exists a,x=Accept a /\ f a=Accept b.
Proof. destruct x;try discriminate. intro ok. eexists;split;[reflexivity|exact ok]. Qed.

(** The full inference method checks application arguments, binder
    domains and let values. Inferring the target of a projection
    also lowers checker fuel. *)
Lemma step rec f env ps :
  (forall g e ty,infer_method rec g e=Accept ty -> uses (present env) e) ->
  forall g e ty,infer_step rec f env ps true g e=Accept ty -> uses (present env) e.
Proof.
  intros recur g e. induction e in g|-*;intros ty ok;cbn [uses];try exact I;
    cbn [infer_step] in ok.
  - unfold present. intro no. unfold get_constant in ok. rewrite no in ok. discriminate.
  - apply bind_ok in ok as (ft & fn & ok). split;[eapply IHe1;exact fn|].
    apply bind_ok in ok as (t & _ & ok). destruct t;try discriminate.
    apply bind_ok in ok as (u & arg & _).
    apply bind_ok in arg as (v & checked & _). eapply IHe2;exact checked.
  - apply bind_ok in ok as (u & dom & ok). apply bind_ok in dom as (v & checked & _).
    apply bind_ok in ok as (bodyTy & body & _). split;[eapply IHe1|eapply IHe2];eassumption.
  - apply bind_ok in ok as (t & dom & ok).
    apply bind_ok in ok as (v & _ & ok). apply bind_ok in ok as (u & _ & ok).
    apply bind_ok in ok as (bodyTy & body & _). split;[eapply IHe1|eapply IHe2];eassumption.
  - apply bind_ok in ok as (u & init & ok). apply bind_ok in ok as (bodyTy & body & _).
    apply bind_ok in init as (t & dom & init). apply bind_ok in init as (v & _ & init).
    apply bind_ok in init as (z & _ & init). apply bind_ok in init as (w & val & _).
    split;[eapply IHe1;exact dom|]. split;[eapply IHe2|eapply IHe3];eassumption.
  - destruct (core_inductive env n) eqn:get;[|discriminate]. split.
    + unfold present. intro no. unfold core_inductive in get. rewrite no in get. discriminate.
    + unfold core_infer_projection in ok. apply bind_ok in ok as (st & arg & _).
      eapply recur;exact arg.
  - eapply IHe;exact ok.
Qed.

Theorem inferred f env ps g e ty : infer f env ps g e=Accept ty -> uses (present env) e.
Proof.
  induction f as [|k ih] in g,e,ty|-*;[discriminate|].
  exact (@step (checker k env ps) k env ps ih g e ty).
Qed.

Lemma checked f env ps g e ty x :
  check f env ps g e ty=Accept x -> uses (present env) e.
Proof.
  destruct x. intro ok. apply check_accepts_conversion in ok as (t & hit & _).
  eapply inferred;exact hit.
Qed.
Lemma header f env n ps ty x : check_header f env n ps ty=Accept x ->
  find_decl n env=None /\ uses (present env) ty.
Proof.
  unfold check_header. destruct (find_decl n env);[discriminate|].
  destruct (negb _);[discriminate|]. destruct (negb _);[discriminate|].
  intro ok. apply bind_ok in ok as (t & hit & _).
  split;[reflexivity|eapply inferred;exact hit].
Qed.

Definition fresh env out := exists d, out=d::env /\ find_decl (decl_name d) env=None /\
  covered (present env) d.

Lemma constant f env n ps ty body kind out :
  checked_constant f env n ps ty body kind=Accept out -> fresh env out.
Proof.
  unfold checked_constant. intro ok. apply bind_ok in ok as (x & checkH & ok).
  apply header in checkH as [free good]. apply bind_ok in ok as (y & checkB & ok).
  injection ok as <-. eexists;split;[reflexivity|]. split;[exact free|].
  split;[exact good|]. cbn [decl_value]. destruct body as [b|];[|exact I].
  destruct (scoped 0 b);[eapply checked;exact checkB|discriminate].
Qed.

Theorem admission f env input out :
  admit f env input=Accept out -> fresh env out.
Proof.
  destruct input;cbn [admit];try discriminate.
  - destruct b;[discriminate|]. destruct (name_mem _ _);[discriminate|]. apply constant.
  - destruct i;try discriminate. intro ok. apply bind_ok in ok as (x & checkH & ok).
    apply header in checkH as [free good]. apply bind_ok in ok as (y & _ & ok).
    apply bind_ok in ok as (z & checkB & ok). apply bind_ok in ok as (p & _ & ok).
    injection ok as <-. eexists;split;[reflexivity|]. split;[exact free|].
    split;[exact good|]. cbn [decl_value]. eapply checked;exact checkB.
  - destruct (name_mem _ _);[discriminate|]. intro ok.
    apply bind_ok in ok as (x & _ & ok). apply bind_ok in ok as (y & _ & ok).
    eapply constant;exact ok.
  - destruct b;[discriminate|]. destruct (name_mem _ _);[discriminate|]. apply constant.
Qed.

(** One-based chronological position in a newest-first table.
    Missing names have stamp zero. *)
Fixpoint stamp (env:environment) n :=
  match env with
  | []=>0
  | d::tail=>if name_eqb n (decl_name d) then S (length tail) else stamp tail n
  end.
Lemma range env n : stamp env n<=length env.
Proof.
  induction env as [|d tail ih];[constructor|].
  cbn [stamp length]. destruct (name_eqb _ _);lia.
Qed.
Lemma positive env n : 0<stamp env n <-> present env n.
Proof.
  unfold present. induction env as [|d tail ih].
  - cbn [stamp find_decl]. split;[lia|contradiction].
  - cbn [stamp find_decl]. destruct (name_eqb _ _);[split;[discriminate|lia]|exact ih].
Qed.

Definition prior env n x := stamp env x<stamp env n /\ present env x.
Definition ordered env :=
  forall n d,find_decl n env=Some d -> covered (prior env n) d.

Lemma preserve env out : fresh env out ->
  forall n,present env n -> find_decl n out=find_decl n env /\ stamp out n=stamp env n.
Proof.
  intros (d & -> & free & _) n p. cbn [find_decl stamp].
  destruct (name_eqb n (decl_name d)) eqn:e;[|auto].
  apply name_eqb_eq in e. exfalso. subst n. exact (p free).
Qed.

Theorem insert env out : ordered env -> fresh env out -> ordered out.
Proof.
  intros old ok. pose proof (@preserve env out ok) as same.
  destruct ok as (d & -> & free & valid). intros n row hit.
  cbn [find_decl] in hit. destruct (name_eqb n (decl_name d)) eqn:head.
  - injection hit as <-. refine (@transport _ _ _ _ valid).
    intros x pres. destruct (same x pres) as [keep eq].
    unfold prior,present. rewrite keep,eq. split;[|assumption].
    cbn [stamp]. rewrite head. apply Nat.lt_succ_r,range.
  - specialize (old n row hit). refine (@transport _ _ _ _ old).
    intros x [lt pres]. destruct (same x pres) as [keep eq].
    unfold prior,present. rewrite keep,eq. cbn [stamp]. rewrite head. auto.
Qed.

Theorem extend f env rs out : check_declarations f env rs=Accept out ->
  ordered env -> ordered out.
Proof.
  induction rs as [|r rs ih] in env|-*.
  - intro ok. injection ok as <-. auto.
  - cbn [check_declarations]. intros ok ord. apply bind_ok in ok as (next & one & rest).
    apply (ih next rest). eapply insert;[exact ord|eapply admission;exact one].
Qed.
Theorem chronological f rs out : check_declarations f [] rs=Accept out -> ordered out.
Proof.
  intro ok. apply (@extend f [] rs out ok). intros n d hit. discriminate.
Qed.

Definition ranked env (r:name->nat) :=
  forall n u, read env n=Some (Forward u) ->
  forall x,In x u -> r x<r n /\ find_decl x env<>None.

Lemma references P w y : uses P (wrap w y) -> forall x,In x w -> P x.
Proof.
  induction w as [|n t ih];[intros _ x []|].
  intros [head rest] x [<-|m];[exact head|exact (ih rest x m)].
Qed.

Lemma inferred_word f env ps g w y ty :
  infer f env ps g (wrap w y)=Accept ty ->
  forall x,In x w -> find_decl x env<>None.
Proof. intro ok. exact (@references _ w y (@inferred f env ps g _ ty ok)). Qed.

Theorem forwarding env : ordered env -> ranked env (stamp env).
Proof.
  intros ord n u get.
  destruct (@HeadStep.link env n u get) as (i & ty & h & j & b & a & hit).
  pose proof (ord n _ hit) as [_ body].
  change (uses (prior env n) a /\ uses (prior env n) (wrap u (EBVar 0))) in body.
  exact (@references _ _ _ (proj2 body)).
Qed.

Theorem public f rs env : check_declarations f [] rs=Accept env ->
  exists r, ranked env r.
Proof. intro ok. exists (stamp env). now apply forwarding,(@chronological f rs). Qed.

Theorem earlier f env rs out : check_declarations f env rs=Accept out ->
  forall n d, find_decl n env=Some d ->
  find_decl n out=Some d /\ stamp out n=stamp env n.
Proof.
  induction rs as [|r rs ih] in env|-*.
  - intro ok. injection ok as <-. auto.
  - cbn [check_declarations]. intros ok n d hit.
    apply bind_ok in ok as (next & one & rest).
    destruct (@preserve env next (@admission f _ _ _ one) n ltac:(unfold present;congruence))
      as [keep eq]. rewrite hit in keep.
    rewrite <-eq. exact (ih next rest n d keep).
Qed.

Print Assumptions monotone.
Print Assumptions transport.
Print Assumptions bind_ok.
Print Assumptions step.
Print Assumptions inferred.
Print Assumptions checked.
Print Assumptions header.
Print Assumptions constant.
Print Assumptions admission.
Print Assumptions range.
Print Assumptions positive.
Print Assumptions preserve.
Print Assumptions insert.
Print Assumptions extend.
Print Assumptions chronological.
Print Assumptions references.
Print Assumptions inferred_word.
Print Assumptions forwarding.
Print Assumptions public.
Print Assumptions earlier.
