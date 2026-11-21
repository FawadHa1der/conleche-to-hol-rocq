(** The arena's string literal keys are UTF-8 bytes. The rich frontend's
    string literals are Unicode scalar values. Names remain byte strings. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax Scan.
Import ListNotations.
Unset Implicit Arguments.
Module AguaLFrontUtf8Syntax.
Definition optionBind{A B}(x:option A)(f:A->option B):option B:=match x with Some x=>f x|None=>None end.
Fixpoint decodeExpr(e:Expr):option Expr:=match e with
|EBVar n=>Some(EBVar n)
|EFVar n ty=>option_map(EFVar n)(decodeExpr ty)
|ESort u=>Some(ESort u)
|EConst n us=>Some(EConst n us)
|EApp f a=>optionBind(decodeExpr f)(fun f'=>option_map(EApp f')(decodeExpr a))
|ELam t b=>optionBind(decodeExpr t)(fun t'=>option_map(ELam t')(decodeExpr b))
|EForall t b=>optionBind(decodeExpr t)(fun t'=>option_map(EForall t')(decodeExpr b))
|ELet t v b=>optionBind(decodeExpr t)(fun t'=>optionBind(decodeExpr v)(fun v'=>option_map(ELet t' v')(decodeExpr b)))
|ELit(LitNat n)=>Some(ELit(LitNat n))
|ELit(LitStr bytes)=>option_map(fun chars=>ELit(LitStr chars))(Scan.decodeUTF8 bytes)
|EProj n i e=>option_map(EProj n i)(decodeExpr e) end.
Theorem decode_expr_unique raw left right:decodeExpr raw=Some left->decodeExpr raw=Some right->left=right.
Proof. congruence. Qed.
Theorem decode_expr_string bytes chars:
 Scan.decodeUTF8 bytes=Some chars->decodeExpr(ELit(LitStr bytes))=Some(ELit(LitStr chars)).
Proof. intro Decoded;cbn[decodeExpr];rewrite Decoded;reflexivity. Qed.
Example latin_non_ascii:decodeExpr(ELit(LitStr[195;169]))=Some(ELit(LitStr[233])).
Proof. vm_compute;reflexivity. Qed.
Example supplementary_non_ascii:decodeExpr(ELit(LitStr[240;159;152;128]))=Some(ELit(LitStr[128512])).
Proof. vm_compute;reflexivity. Qed.
Example nested_non_ascii:
 decodeExpr(ELet(ESort LZero)(ELit(LitStr[195;169]))
 (EProj(NStr NAnon[195;169])0(EApp(ELit(LitStr[240;159;152;128]))(EFVar 1(ELit(LitStr[195;169]))))))=
 Some(ELet(ESort LZero)(ELit(LitStr[233]))
 (EProj(NStr NAnon[195;169])0(EApp(ELit(LitStr[128512]))(EFVar 1(ELit(LitStr[233])))))).
Proof. vm_compute;reflexivity. Qed.
End AguaLFrontUtf8Syntax.
Print Assumptions AguaLFrontUtf8Syntax.nested_non_ascii.
