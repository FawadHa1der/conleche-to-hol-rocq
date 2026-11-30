(** Every accepted original installation iteration exposes its real record
    installer call, checked pointer write and recursive traversal call. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLRuntimeSelectedReturn AguaLFrontInductiveInstallCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLRuntimeSelectedReturn AguaLFrontInductiveInstallCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveInstallCalls.
Local Opaque invoke exec U W add mul set64 bound installVectorElement installVectorStore installVectorNext.
Theorem install_vector_stopped p k fn helper pointer s signal final:
 U(locals s 2)<=U(locals s 3)->step p k(installVectorBody fn helper pointer)s=Ok(signal,final)->
 signal=Returned[W 0]/\final=s.
Proof.
 intros Bound Run.
 assert(Test:(U(locals s 2)<=?U(locals s 3))=true)by(apply Z.leb_le;exact Bound).
 assert(Selected:evalC(Compare Ule(Var 2)(Var 3))s=Ok true).
 { cbn[evalC evalCmp evalE bind];rewrite Test;reflexivity. }
 exact(runtime_immediate_return p k(Compare Ule(Var 2)(Var 3))[Const(W 0)](installVectorElement fn helper pointer)s[W 0]signal final Selected eq_refl Run).
Qed.
Theorem install_vector_active p k fn helper pointer s signal final:
 U(locals s 3)<U(locals s 2)->step p k(installVectorBody fn helper pointer)s=Ok(signal,final)->
 step p k(installVectorElement fn helper pointer)s=Ok(signal,final).
Proof.
 intros Bound Run.
 assert(Test:(U(locals s 2)<=?U(locals s 3))=false)by(apply Z.leb_gt;exact Bound).
 assert(Selected:evalC(Compare Ule(Var 2)(Var 3))s=Ok false).
 { cbn[evalC evalCmp evalE bind];rewrite Test;reflexivity. }
 exact(runtime_skip_branch p k(Compare Ule(Var 2)(Var 3))(Return[Const(W 0)])(installVectorElement fn helper pointer)s signal final Selected Run).
Qed.
Local Transparent installVectorElement.
Theorem install_vector_element p k fn helper pointer s signal final:
 step p k(installVectorElement fn helper pointer)s=Ok(signal,final)->
 exists input values after,evalE pointer s=Ok input/\invoke p k helper[input]s=Ok(values,after)/\
 step p k(installVectorStore fn)(setLocs after[4%nat]values)=Ok(signal,final).
Proof.
 intro Run;unfold installVectorElement in Run;cbn[step evalArgs bind]in Run.
 destruct(evalE pointer s)as[input|error]eqn:Input;cbn[bind]in Run;[|discriminate Run].
 destruct(invoke p k helper[input]s)as[[values after]|error]eqn:Call;cbn[bind]in Run;[|discriminate Run].
 exists input,values,after;repeat split;assumption.
Qed.
Local Opaque installVectorElement.
Local Transparent installVectorStore.
Theorem install_vector_write p k fn s signal final:
 step p k(installVectorStore fn)s=Ok(signal,final)->
 bound(add(locals s 0)(locals s 3))(words(heap s)(tier0 68))=true/\
 step p k(installVectorNext fn)(setHeap s(set64(heap s)(tier0 68)(add(locals s 0)(locals s 3))(locals s 4)))=Ok(signal,final).
Proof.
 intro Run;unfold installVectorStore in Run;cbn[step evalE evalBin bind]in Run.
 destruct(bound(add(locals s 0)(locals s 3))(words(heap s)(tier0 68)))eqn:Bound;cbn[bind]in Run;[split;[reflexivity|exact Run]|discriminate Run].
Qed.
Local Opaque installVectorStore.
Local Transparent installVectorNext.
Theorem install_vector_next p k fn s signal final:
 step p k(installVectorNext fn)s=Ok(signal,final)->
 exists values after,invoke p k fn[locals s 0;locals s 1;locals s 2;add(locals s 3)(W 1)]s=Ok(values,after)/\
 signal=Returned[W 0]/\final=setLocs after[5%nat]values.
Proof.
 intro Run;unfold installVectorNext in Run;cbn[step evalArgs evalE evalBin bind]in Run.
 destruct(invoke p k fn[locals s 0;locals s 1;locals s 2;add(locals s 3)(W 1)]s)as[[values after]|error]eqn:Call;cbn[bind]in Run;[|discriminate Run].
 injection Run as Signal Final;exists values,after;repeat split;auto.
Qed.
End AguaLFrontInductiveInstallCalls.
Print Assumptions AguaLFrontInductiveInstallCalls.install_vector_next.
