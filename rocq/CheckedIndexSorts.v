(** The actual index checker returns one inferred universe per index.
    Its tuple universe is their maximum, independently of the payload
    universe. Restricting universe parameters reproduces upstream idxUniv
    without requiring inferred sorts to mention only declaration parameters. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia Bool.Bool.
From ConLeche Require Import Syntax BlockParts BlockInstall OpenSyntaxFacts FormerCheckFacts.
Import ListNotations.
Unset Implicit Arguments.
Module CheckedIndexSorts.
Import BlockInstallation.
Fixpoint join (sorts:list Level):Level:=match sorts with []=>LZero|u::us=>LMax u(join us)end.
Definition restricted ks sorts:=Level_subst ks(map LParam ks)(join sorts).
Lemma join_bound:forall sorts j u,nth_error sorts j=Some u->forall phi,Level_eval phi u<=Level_eval phi(join sorts).
Proof.
  induction sorts as[|s sorts ih];intros[|j]u he phi;try discriminate;cbn[join Level_eval].
  - inversion he;apply Nat.le_max_l.
  - eapply Nat.le_trans;[exact(ih j u he phi)|apply Nat.le_max_r].
Qed.
Lemma join_fold:forall sorts phi a,
  fold_left Nat.max(map(Level_eval phi)sorts)a=Nat.max a(Level_eval phi(join sorts)).
Proof.
  induction sorts as[|u sorts ih];intros phi a;cbn[map fold_left join Level_eval];[symmetry;apply Nat.max_0_r|].
  rewrite ih,Nat.max_assoc;reflexivity.
Qed.
Lemma restricted_eval:forall ks sorts phi,
  Level_eval phi(restricted ks sorts)=fold_left Nat.max(map(Level_eval(Level_substFn phi ks(map LParam ks)))sorts)0.
Proof. intros;unfold restricted;rewrite Level_eval_subst,join_fold,Nat.max_0_l;reflexivity. Qed.
Lemma substitution_defined:forall ks vs,Forall(fun v=>Level_allParamsDefined ks v=true)vs->forall keys u,
  Level_allParamsDefined ks(Level_subst keys vs u)=true.
Proof.
  intros ks vs hv keys u;induction u;cbn[Level_subst Level_allParamsDefined];try rewrite IHu;try rewrite IHu1,IHu2;try reflexivity.
  revert keys vs hv;induction keys as[|k keys ih];intros[|v vs]hv;cbn[Level_subst_go Level_allParamsDefined];try reflexivity.
  inversion hv;subst;destruct(Name_eqb k n);[assumption|apply ih;assumption].
Qed.
Lemma restricted_defined:forall ks sorts,Level_allParamsDefined ks(restricted ks sorts)=true.
Proof.
  intros;apply substitution_defined;apply Forall_forall;intros u hu;apply in_map_iff in hu as[n[<- hn]].
  cbn[Level_allParamsDefined];apply FormerCheckFacts.name_mem_true;exact hn.
Qed.
Theorem fields:forall ops env s np fvs n sorts,
  checkStructFieldSortsI ops env true false s np fvs [] n=ret sorts->
  length sorts=n /\forall j u,nth_error sorts j=Some u->exists fv ty,
    nth_error fvs j=Some fv /\opInfer ops env(np+j)(fvarTypeD fv)=ret ty /\opEnsureSort ops env(np+j)ty=ret u.
Proof.
  intros ops env s np fvs n;induction n;intros sorts hr;cbn[checkStructFieldSortsI]in hr.
  - inversion hr;subst;split;[reflexivity|intros[|j]u h;discriminate].
  - apply bind_ok in hr as[fv[hfv hr]];apply bind_ok in hr as[ty[ht hr]];apply bind_ok in hr as[u[hu hr]];
      apply bind_ok in hr as[[][hg hr]];apply bind_ok in hr as[us[hus hr]];inversion hr;subst sorts.
    apply unwrap_ok in hfv;destruct(IHn us hus)as[hlen hi];split;[rewrite length_app;cbn[length];lia|].
    intros j v hv;destruct(Nat.lt_ge_cases j n)as[hj|hj].
    + rewrite nth_error_app1 in hv by lia;exact(hi j v hv).
    + assert(j=n).
      { assert(j<length(us++[u]))by(apply nth_error_Some;rewrite hv;discriminate).
        rewrite length_app,hlen in H;cbn[length]in H;lia. }
      subst j;rewrite nth_error_app2 in hv by lia;rewrite hlen,Nat.sub_diag in hv;inversion hv;subst v.
      exists fv,ty;repeat split;assumption.
Qed.
Theorem block:forall ops env p members sorts,
  checkBlockIdxSorts ops env p members=ret sorts->length sorts=length members /\
  forall m ms cv,nth_error members m=Some(ms,cv)->exists fvs tail us,
    nth_error sorts m=Some us /\
    openPisAtFvars(InductiveBlocks.bs_nP p+InductiveBlocks.ms_nIdx ms)(cv_type cv)0=Some(fvs,tail) /\
    checkStructFieldSortsI ops env true false(InductiveBlocks.bs_resSort p)(InductiveBlocks.bs_nP p)
      (skipn(InductiveBlocks.bs_nP p)fvs)[](InductiveBlocks.ms_nIdx ms)=ret us.
Proof.
  intros ops env p members;induction members as[|[ms cv]members ih];intros sorts hr;cbn[checkBlockIdxSorts]in hr.
  - inversion hr;subst;split;[reflexivity|intros[|m]a b h;discriminate].
  - apply bind_ok in hr as[[vs tail][ho hr]];apply bind_ok in hr as[us[hu hr]];
      apply bind_ok in hr as[rest[hh hr]];inversion hr;subst sorts;apply unwrap_ok in ho.
    destruct(ih rest hh)as[hlen hrows];split;[cbn[length];lia|].
    intros[|m]a b hm;[inversion hm;subst;exists vs,tail,us;auto|].
    destruct(hrows m a b hm)as[fvs[t[ss[hs[hopen hcheck]]]]];exists fvs,t,ss;auto.
Qed.
End CheckedIndexSorts.
Print Assumptions CheckedIndexSorts.block.
Print Assumptions CheckedIndexSorts.restricted_eval.
