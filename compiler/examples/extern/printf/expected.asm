	.att_syntax
	.text
	.p2align	5
	.global	main
	.type	main, %function
main:
	movq	%rsp, %rax
	leaq	-8(%rsp), %rsp
	andq	$-16, %rsp
	movq	%rax, (%rsp)
	movl	$20, %esi
	leaq	glob_data + 0(%rip), %rdi
	call	printf
	movl	$0, %eax
	movq	(%rsp), %rsp
	ret
	.data
	.p2align	5
glob_data:
G$fmt:
	.byte	 73,  32,  97, 109,  32,  37, 100,  32, 121, 101,  97, 114, 115,  32, 111, 108
	.byte	100,  10,   0
	.ident	"Jasmin Compiler @VERSION@"
	.section	".note.GNU-stack", "", %progbits
