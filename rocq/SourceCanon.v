(** Source Kernel/Canon.lean: level-parameter canonicalization and its
    lockstep expression comparison. It preserves constant names and all
    rule metadata; only inductive capabilities are erased for pin matching. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax SyntaxEquality BasisSyntax.
Import ListNotations.
Unset Implicit Arguments.
Module SourceCanon.
Definition eqTest {A}(dec:forall x y:A,{x=y}+{x<>y})x y:=if dec x y then true else false.
Lemma eqTest_true : forall A dec(x y:A),eqTest dec x y=true <->x=y.
Proof. intros A dec x y;unfold eqTest;destruct(dec x y);intuition discriminate. Qed.
Fixpoint canonLevel(m:Name->Name)u:=match u with
  | LZero=>LZero|LSucc u=>LSucc(canonLevel m u)
  | LMax u v=>LMax(canonLevel m u)(canonLevel m v)
  | LIMax u v=>LIMax(canonLevel m u)(canonLevel m v)|LParam n=>LParam(m n)end.
Fixpoint canonExpr(m:Name->Name)e:=match e with
  | EBVar i=>EBVar i|EFVar i ty=>EFVar i(canonExpr m ty)
  | ESort u=>ESort(canonLevel m u)|EConst n us=>EConst n(map(canonLevel m)us)
  | EApp f a=>EApp(canonExpr m f)(canonExpr m a)
  | ELam ty b=>ELam(canonExpr m ty)(canonExpr m b)
  | EForall ty b=>EForall(canonExpr m ty)(canonExpr m b)
  | ELet ty v b=>ELet(canonExpr m ty)(canonExpr m v)(canonExpr m b)
  | ELit l=>ELit l|EProj s i e=>EProj s i(canonExpr m e)end.
Fixpoint findIndex n ps:=match ps with
  | []=>None|p::rest=>if Name_eqb p n then Some 0 else option_map S(findIndex n rest)end.
Definition canonNameMap ps n:=match findIndex n ps with Some i=>NNum NAnon i|None=>n end.
Definition numbered n:=map(NNum NAnon)(seq 0 n).
Definition canonVal cv:=mkConstantVal(cv_name cv)(numbered(length(cv_lparams cv)))
  (canonExpr(canonNameMap(cv_lparams cv))(cv_type cv)).
Definition replaceRhs r e:=mkRecRule(rr_ctor r)(rr_nfields r)(rr_ctorParams r)
  (rr_fire r)e(rr_k r)(rr_eta r).
Definition canonRule m r:=replaceRhs r(canonExpr m(rr_rhs r)).
Definition canonInfo ci:=
  let cv:=canonVal(toConstantVal ci)in let m:=canonNameMap(cv_lparams(toConstantVal ci))in
  match ci with
  | CIAxiom _=>CIAxiom cv|CIDefn _ v h=>CIDefn cv(canonExpr m v)h|CIThm _=>CIThm cv
  | CIInd _ _=>CIInd cv BasisSyntax.defaultCaps|CICtor _ np nf=>CICtor cv np nf
  | CIRec _ mi rp rs=>CIRec cv mi rp(map(canonRule m)rs)end.
Fixpoint exprEqFast m m' a b:=match a,b with
  | EBVar i,EBVar j=>Nat.eqb i j
  | EFVar i t,EFVar j t'=>Nat.eqb i j &&exprEqFast m m' t t'
  | ESort u,ESort v=>Level_eqb(canonLevel m u)(canonLevel m' v)
  | EConst n us,EConst n' us'=>Name_eqb n n' &&
      eqTest(list_eq_dec level_eq_dec)(map(canonLevel m)us)(map(canonLevel m')us')
  | EApp f a,EApp f' a'=>exprEqFast m m' f f' &&exprEqFast m m' a a'
  | ELam t b,ELam t' b'=>exprEqFast m m' t t' &&exprEqFast m m' b b'
  | EForall t b,EForall t' b'=>exprEqFast m m' t t' &&exprEqFast m m' b b'
  | ELet t v b,ELet t' v' b'=>exprEqFast m m' t t' &&exprEqFast m m' v v' &&exprEqFast m m' b b'
  | ELit l,ELit l'=>eqTest literal_eq_dec l l'
  | EProj s i e,EProj s' i' e'=>Name_eqb s s' &&Nat.eqb i i' &&exprEqFast m m' e e'
  | _,_=>false end.
Theorem exprEqFast_spec : forall m m' a b,exprEqFast m m' a b=true <->canonExpr m a=canonExpr m' b.
Proof.
  intros m m' a;induction a as[i|i ty ih|u|n us|f ihf x ihx|ty iht b ihb|ty iht b ihb|
    ty iht v ihv b ihb|l|s i e ih];intros other;destruct other;
    cbn[exprEqFast canonExpr];repeat rewrite andb_true_iff;
    rewrite ?Nat.eqb_eq,?Name_eqb_eq,?Level_eqb_eq,?eqTest_true,?ih,?ihf,?ihx,?iht,?ihb,?ihv;
    intuition congruence.
Qed.
Definition valEqFast a b:=Name_eqb(cv_name a)(cv_name b) &&
  Nat.eqb(length(cv_lparams a))(length(cv_lparams b)) &&
  exprEqFast(canonNameMap(cv_lparams a))(canonNameMap(cv_lparams b))(cv_type a)(cv_type b).
Lemma numbered_eq : forall n m,numbered n=numbered m <->n=m.
Proof.
  intros n m;split;[intro h;apply(f_equal(@length Name))in h;unfold numbered in h;
    rewrite !length_map,!length_seq in h;exact h|intro h;subst m;reflexivity].
Qed.
Theorem valEqFast_spec : forall a b,valEqFast a b=true <->canonVal a=canonVal b.
Proof.
  intros a b;unfold valEqFast,canonVal;rewrite !andb_true_iff,Name_eqb_eq,Nat.eqb_eq,exprEqFast_spec.
  split.
  - intros[[hn hl]ht];rewrite hn,hl,ht;reflexivity.
  - intro h;inversion h;repeat split;try assumption;apply numbered_eq;assumption.
Qed.
Fixpoint rulesEqFast m m' rs rs':=match rs,rs' with
  | [],[]=>true
  | r::rest,r'::rest'=>eqTest rule_eq_dec(replaceRhs r(EBVar 0))(replaceRhs r'(EBVar 0)) &&
      exprEqFast m m'(rr_rhs r)(rr_rhs r') &&rulesEqFast m m' rest rest'
  | _,_=>false end.
Theorem rulesEqFast_spec : forall m m' rs rs',rulesEqFast m m' rs rs'=true <->
  map(canonRule m)rs=map(canonRule m')rs'.
Proof.
  intros m m' rs;induction rs as[|r rs ih];intros rs';destruct rs' as[|r' rs'];
    cbn[rulesEqFast map];try(intuition discriminate).
  rewrite !andb_true_iff,eqTest_true,exprEqFast_spec,ih.
  destruct r as[c nf np fire rhs k eta],r' as[c' nf' np' fire' rhs' k' eta'];
    unfold canonRule,replaceRhs;cbn[rr_rhs rr_ctor rr_nfields rr_ctorParams rr_fire rr_k rr_eta].
  split.
  - intros[[hmeta hrhs]htail];inversion hmeta;subst;now rewrite hrhs,htail.
  - intro h;injection h as hr htail;inversion hr;subst;repeat split;auto.
Qed.
Definition infoEqFast a b:=match a,b with
  | CIAxiom cv,CIAxiom cv'|CIThm cv,CIThm cv'|CIInd cv _,CIInd cv' _=>valEqFast cv cv'
  | CIDefn cv v h,CIDefn cv' v' h'=>valEqFast cv cv' &&
      exprEqFast(canonNameMap(cv_lparams cv))(canonNameMap(cv_lparams cv'))v v' &&eqTest hint_eq_dec h h'
  | CICtor cv np nf,CICtor cv' np' nf'=>valEqFast cv cv' &&Nat.eqb np np' &&Nat.eqb nf nf'
  | CIRec cv mi rp rs,CIRec cv' mi' rp' rs'=>valEqFast cv cv' &&Nat.eqb mi mi' &&Nat.eqb rp rp' &&
      rulesEqFast(canonNameMap(cv_lparams cv))(canonNameMap(cv_lparams cv'))rs rs'
  | _,_=>false end.
Theorem infoEqFast_spec : forall a b,infoEqFast a b=true <->canonInfo a=canonInfo b.
Proof.
  intros a b;destruct a,b;cbn[infoEqFast canonInfo toConstantVal];
    rewrite ?andb_true_iff,?valEqFast_spec,?exprEqFast_spec,?eqTest_true,?Nat.eqb_eq,?rulesEqFast_spec;
    intuition congruence.
Qed.
Fixpoint listEqFast xs ys:=match xs,ys with
  | [],[]=>true|x::xs,y::ys=>infoEqFast x y &&listEqFast xs ys|_,_=>false end.
Theorem listEqFast_spec : forall xs ys,listEqFast xs ys=true <->map canonInfo xs=map canonInfo ys.
Proof.
  induction xs as[|x xs ih];intros ys;destruct ys as[|y ys];cbn[listEqFast map];
    rewrite ?andb_true_iff,?infoEqFast_spec,?ih;intuition congruence.
Qed.
End SourceCanon.
Print Assumptions SourceCanon.infoEqFast_spec.
Print Assumptions SourceCanon.listEqFast_spec.
