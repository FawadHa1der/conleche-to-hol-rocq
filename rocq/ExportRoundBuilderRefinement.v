(** Successful source table-entry construction depends only on successful
    lookup answers; deferred and failed computations cannot invent a value. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax ScanTypes Scan ExportC ExportRoundBuilders.
Import ListNotations ExportRoundBuilders.
Unset Implicit Arguments.
Module ExportRoundBuilderRefinement.
Definition Refines E F A(r:(E+A)%type)(s:(F+A)%type):=forall v,r=inr v->s=inr v.
Theorem value E F A(v:A):Refines E F A(inr v)(inr v).
Proof. intros w Eq;inversion Eq;reflexivity. Qed.
Theorem failure E F A(e:E)(s:(F+A)%type):Refines E F A(inl e)s.
Proof. intros w Eq;discriminate. Qed.
Theorem bind_refines E F A B(r:(E+A)%type)(s:(F+A)%type)f g:
 Refines E F A r s->(forall v,Refines E F B(f v)(g v))->
 Refines E F B(bind E r f)(bind F s g).
Proof.
 intros R FG v;destruct r as[e|a];cbn[bind];[discriminate|].
 rewrite(R a eq_refl);cbn[bind];apply FG.
Qed.
Theorem map_refines E F A B(f:A->(E+B)%type)(g:A->(F+B)%type)xs:
 (forall x,Refines E F B(f x)(g x))->Refines E F(list B)(mapM E f xs)(mapM F g xs).
Proof.
 intro FG;induction xs as[|x xs IH];cbn[mapM];[apply value|].
 apply bind_refines;[apply FG|intro y;apply bind_refines;[exact IH|intro;apply value]].
Qed.
Section Lookups.
Variables E F:Type.
Variables(L:Lk E)(S:Lk F).
Hypotheses(Hn:forall j,Refines E F Name(name E L j)(name F S j))
 (Hl:forall j,Refines E F Level(level E L j)(level F S j))
 (He:forall j,Refines E F Expr(expr E L j)(expr F S j)).
Ltac forward:=first[apply value|apply Hn|apply Hl|apply He|apply map_refines;exact Hl|
 apply bind_refines;[forward|intro;forward]].
Theorem name_refines r:Refines E F Name(nameOf E L r)(nameOf F S r).
Proof. destruct r;cbn[nameOf];forward. Qed.
Theorem level_refines r:Refines E F Level(levelOf E L r)(levelOf F S r).
Proof. destruct r;cbn[levelOf];forward. Qed.
Theorem expr_refines bad other r:Refines E F Expr(exprOf E bad L r)(exprOf F other S r).
Proof.
 destruct r;cbn[exprOf];try forward.
 destruct(Scan.decodeUTF8 s);[apply value|apply failure].
Qed.
End Lookups.
Theorem serial_name E L S r v:
 (forall j,Refines E ExportC.Failure Name(name E L j)(ExportC.name S j))->
 nameOf E L r=inr v->ExportC.nameOf S r=inr v.
Proof. intro H;apply(name_refines E ExportC.Failure L(fromExport S)H r v). Qed.
Theorem serial_level E L S r v:
 (forall j,Refines E ExportC.Failure Name(name E L j)(ExportC.name S j))->
 (forall j,Refines E ExportC.Failure Level(level E L j)(ExportC.level S j))->
 levelOf E L r=inr v->ExportC.levelOf S r=inr v.
Proof. intros Hn Hl;apply(level_refines E ExportC.Failure L(fromExport S)Hn Hl r v). Qed.
Theorem serial_expr E bad L S r v:
 (forall j,Refines E ExportC.Failure Name(name E L j)(ExportC.name S j))->
 (forall j,Refines E ExportC.Failure Level(level E L j)(ExportC.level S j))->
 (forall j,Refines E ExportC.Failure Expr(expr E L j)(ExportC.expr S j))->
 exprOf E bad L r=inr v->ExportC.exprOf S r=inr v.
Proof.
 intros Hn Hl He;apply(expr_refines E ExportC.Failure L(fromExport S)Hn Hl He bad
  (ExportC.ParseFailure ExportC.InvalidStringLiteral)r v).
Qed.
End ExportRoundBuilderRefinement.
Print Assumptions ExportRoundBuilderRefinement.serial_expr.
