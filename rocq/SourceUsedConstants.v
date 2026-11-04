(** Exact seen-node traversal from Frontend/NatOpGround.lean. The finite
    seen set is represented by a list with decidable structural equality;
    only membership matters, while name accumulator order is retained. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax SyntaxEquality CoreNative NatOperationChecks.
Import ListNotations.
Unset Implicit Arguments.
Module SourceUsedConstants.
Definition State:=(list Expr*list Name)%type.
Fixpoint go(seen:list Expr)(acc:list Name)(e:Expr):State:=
  if in_dec expr_eq_dec e seen then(seen,acc)else
  let seen':=e::seen in
  match e with
  | EConst n _=>(seen',acc++[n])
  | EApp f a|ELam f a|EForall f a=>let '(s,ns):=go seen' acc f in go s ns a
  | ELet ty v b=>let '(s,ns):=go seen' acc ty in let '(s',ns'):=go s ns v in go s' ns' b
  | EProj n _ x=>go seen'(acc++[n])x
  | EFVar _ ty=>go seen' acc ty
  | _=>(seen',acc)end.
Definition visit(st:State)e:=go(fst st)(snd st)e.
Definition info(st:State)ci:=
  let st':=visit st(cv_type(toConstantVal ci))in
  match ci with CIRec _ _ _ rules=>fold_left(fun st r=>visit st(rr_rhs r))rules st'|_=>st' end.
Definition used d:=match d with
  | DeclAxiom cv=>snd(go[][](cv_type cv))
  | DeclDefn cv v _|DeclThm cv v|DeclOpaque cv v=>snd(visit(go[][](cv_type cv))v)
  | DeclInd block _=>snd(fold_left info block([],[]))
  | DeclBasis _|DeclQuot _ _=>[]end.
Definition operation d:=match d with
  | DeclDefn cv _ _=>if Name_mem(cv_name cv)CoreNative.natDivModNames ||Name_mem(cv_name cv)CoreNative.natOpNames
      then Some(cv_name cv)else None
  | _=>None end.
Theorem hit : forall seen acc e,In e seen ->go seen acc e=(seen,acc).
Proof. intros seen acc e h;destruct e;cbn[go];destruct(in_dec expr_eq_dec _ seen);first[reflexivity|contradiction]. Qed.
Theorem accumulator : forall e seen acc,exists added,snd(go seen acc e)=acc++added.
Proof.
  induction e;intros seen acc;cbn[go];destruct(in_dec expr_eq_dec _ seen);
    try(exists[];cbn[snd];rewrite app_nil_r;reflexivity).
  - apply IHe.
  - exists[n];reflexivity.
  - destruct(IHe1(EApp e1 e2::seen)acc)as[a ha].
    destruct(go(EApp e1 e2::seen)acc e1)as[s ns];cbn[snd]in ha.
    destruct(IHe2 s ns)as[b hb];exists(a++b);rewrite hb,ha,app_assoc;reflexivity.
  - destruct(IHe1(ELam e1 e2::seen)acc)as[a ha].
    destruct(go(ELam e1 e2::seen)acc e1)as[s ns];cbn[snd]in ha.
    destruct(IHe2 s ns)as[b hb];exists(a++b);rewrite hb,ha,app_assoc;reflexivity.
  - destruct(IHe1(EForall e1 e2::seen)acc)as[a ha].
    destruct(go(EForall e1 e2::seen)acc e1)as[s ns];cbn[snd]in ha.
    destruct(IHe2 s ns)as[b hb];exists(a++b);rewrite hb,ha,app_assoc;reflexivity.
  - destruct(IHe1(ELet e1 e2 e3::seen)acc)as[a ha].
    destruct(go(ELet e1 e2 e3::seen)acc e1)as[s ns];cbn[snd]in ha.
    destruct(IHe2 s ns)as[b hb];destruct(go s ns e2)as[s' ns'];cbn[snd]in hb.
    destruct(IHe3 s' ns')as[c hc];exists(a++b++c);rewrite hc,hb,ha,!app_assoc;reflexivity.
  - destruct(IHe(EProj n n0 e::seen)(acc++[n]))as[a ha];exists(n::a);rewrite ha,<-app_assoc;reflexivity.
Qed.
Example shared_node_once : used(DeclDefn(mkConstantVal NAnon[](EConst natName[]))(EConst natName[])HintOpaque)=[natName].
Proof. vm_compute;reflexivity. Qed.
End SourceUsedConstants.
Print Assumptions SourceUsedConstants.accumulator.
