	.att_syntax
	.text
	.p2align	5
	.global	run_add_u64
	.global	run_add_u32
	.type	run_add_u64, %function
run_add_u64:
	movq	%rsp, %rax
	leaq	-8(%rsp), %rsp
	andq	$-16, %rsp
	movq	%rax, (%rsp)
	call	arith__U64__add
	movq	(%rsp), %rsp
	ret
	.type	run_add_u32, %function
run_add_u32:
	movq	%rsp, %rax
	leaq	-8(%rsp), %rsp
	andq	$-16, %rsp
	movq	%rax, (%rsp)
	call	arith__U32__add
	movq	(%rsp), %rsp
	ret
	.ident	"Jasmin Compiler @VERSION@"
	.section	".note.GNU-stack", "", %progbits
