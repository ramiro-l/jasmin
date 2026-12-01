	.att_syntax
	.text
	.p2align	5
	.global	probe
	.type	probe, %function
probe:
	movq	%rsp, %rax
	leaq	-56(%rsp), %rsp
	andq	$-16, %rsp
	movq	%r15, (%rsp)
	movq	%r14, 8(%rsp)
	movq	%r13, 16(%rsp)
	movq	%r12, 24(%rsp)
	movq	%rbp, 32(%rsp)
	movq	%rbx, 40(%rsp)
	movq	%rax, 48(%rsp)
	movq	$1, %r15
	movq	$2, %rbx
	movq	$3, %rbp
	movq	$4, %r12
	movq	$5, %r13
	movq	$6, %r14
	call	mix_registers
	addq	%rbx, %r15
	addq	%rbp, %r15
	addq	%r12, %r15
	addq	%r13, %r15
	addq	%r14, %r15
	movq	%r15, %rax
	movq	(%rsp), %r15
	movq	8(%rsp), %r14
	movq	16(%rsp), %r13
	movq	24(%rsp), %r12
	movq	32(%rsp), %rbp
	movq	40(%rsp), %rbx
	movq	48(%rsp), %rsp
	ret
	.ident	"Jasmin Compiler @VERSION@"
	.section	".note.GNU-stack", "", %progbits
