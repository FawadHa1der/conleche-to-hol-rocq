(** Native result name support follows from installed named-operation
    support and the actual literal-capability guard. The input need not be
    semantically inhabited. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax BlockInstall CoreLiterals CoreNative CoreReduction SourceResolveSyntax SourceResolveLiteral.
Unset Implicit Arguments.
Module SourceResolveNative.
Import BlockInstallation CoreLiterals SourceResolveSyntax.
Definition Installed env:=forall c,Name_mem c CoreNative.binaryNames=true->CoreNative.natOpStored env c=true->
  forall a b out,CoreNative.natOpResult c a b=Some out->R env out.
Theorem native:forall env,Installed env->forall r d e out,
  CoreNative.reduceNat(CoreReduction.checkerOps r)env d e=ret(Some out)->R env out.
Proof.
  intros env installed r d e out hr;destruct e;cbn[CoreNative.reduceNat]in hr;try discriminate.
  destruct e1;cbn[CoreNative.reduceNat]in hr;try discriminate.
  - destruct l;[|discriminate];destruct(Name_eqb n natSuccName&&natLitSupported env)eqn:hg;[|discriminate].
    apply bind_ok in hr as[w[hw hr]];destruct(rawNatLit w);[|discriminate];inversion hr;subst out.
    apply SourceResolveLiteral.nat_guard;apply andb_true_iff in hg;exact(proj2 hg).
  - destruct e1_1;cbn[CoreNative.reduceNat]in hr;try discriminate;destruct l;[|discriminate].
    destruct(Name_mem n CoreNative.binaryNames&&CoreNative.natOpStored env n)eqn:hg.
    + apply bind_ok in hr as[wa[hwa hr]];destruct(rawNatLit wa)as[na|];[|discriminate].
      apply bind_ok in hr as[wb[hwb hr]];destruct(rawNatLit wb)as[nb|];[|discriminate].
      inversion hr;apply andb_true_iff in hg as[hn hs];exact(installed n hn hs na nb out H0).
    + destruct(Name_mem n CoreNative.natOpWfNames&&natLitSupported env);[|discriminate].
      apply bind_ok in hr as[wa[hwa hr]];destruct(rawNatLit wa);[|discriminate].
      apply bind_ok in hr as[wb[hwb hr]];destruct(rawNatLit wb);discriminate.
Qed.
End SourceResolveNative.
Print Assumptions SourceResolveNative.native.
